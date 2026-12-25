import ConvexGraph.Monomial
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# §3.2 and §4.1. Affine changes of ordinary bivariate coefficients

A translation and a shear are instances of X ↦ X + cY^p with p ≤ 1.
Both act by unit triangular matrices, with the exponent of X ordered first.
The second-coordinate version follows by interchanging the two exponents.
-/

noncomputable section
namespace ConvexGraph.Packing
open ConvexGraph.Adapted Matrix

variable {d p : ℕ}

/-- A key with no ties supplies an order for a triangular determinant. -/
theorem det_by_key {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    {M : Matrix ι ι ℝ} (key : ι → α) (hkey : Function.Injective key)
    (ht : M.BlockTriangular key) : M.det = ∏ i, M i i := by
  letI : LinearOrder ι := LinearOrder.lift' key hkey
  apply Matrix.det_of_upperTriangular
  intro i j h
  exact ht h

/-- The row of the term with X-degree k in (X+cY^p)^i Y^r. -/
def shearRow (hp : p ≤ 1) (j : Idx d) (k : Fin (j.val.1+1)) : Idx d :=
  ⟨(k.val, p * (j.val.1 - k.val) + j.val.2), by
    have hh := Nat.mul_le_mul_right (j.val.1 - k.val) hp
    rw [one_mul] at hh
    have := j.property
    have := k.isLt
    dsimp
    omega⟩

def shearMatrix (d : ℕ) (hp : p ≤ 1) (c : ℝ) : Matrix (Idx d) (Idx d) ℝ :=
  Matrix.of fun i j => ∑ k : Fin (j.val.1+1),
    if i = shearRow hp j k then c ^ (j.val.1 - k.val) * (j.val.1.choose k.val : ℝ) else 0

theorem shear_diagonal (hp : p ≤ 1) (c : ℝ) (j : Idx d) :
    shearMatrix d hp c j j = 1 := by
  unfold shearMatrix
  rw [Matrix.of_apply, Finset.sum_eq_single_of_mem (Fin.last j.val.1) (Finset.mem_univ _)]
  · have he : j = shearRow hp j (Fin.last j.val.1) := by
      apply Subtype.ext
      simp [shearRow]
    rw [if_pos he]
    simp
  intro k _ hne
  apply if_neg
  intro hk
  apply hne
  apply Fin.ext
  exact congrArg (fun i : Idx d => i.val.1) hk.symm

theorem shear_det (d : ℕ) (hp : p ≤ 1) (c : ℝ) : (shearMatrix d hp c).det = 1 := by
  have ht : (shearMatrix d hp c).BlockTriangular (fun i => toLex i.val) := by
    intro i j h
    unfold shearMatrix
    rw [Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro k _
    apply if_neg
    rintro rfl
    change toLex j.val < toLex (shearRow hp j k).val at h
    rw [Prod.Lex.toLex_lt_toLex] at h
    dsimp [shearRow] at h
    rcases h with hh | ⟨he, hh⟩
    · omega
    · simp [he] at hh
  have hk : Function.Injective (fun i : Idx d => toLex i.val) :=
    fun _ _ h => Subtype.ext (toLex.injective h)
  rw [det_by_key _ hk ht]
  simp [shear_diagonal]

theorem mon_shear (d : ℕ) (hp : p ≤ 1) (c X Y : ℝ) :
    mon d X Y ᵥ* shearMatrix d hp c = mon d (X + c * Y^p) Y := by
  funext j
  simp only [vecMul, dotProduct, shearMatrix, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  change _ = (X + c * Y ^ p) ^ j.val.1 * Y ^ j.val.2
  rw [add_pow, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single_of_mem (shearRow hp j k) (Finset.mem_univ _), if_pos rfl]
  · simp only [mon, shearRow, pow_add, pow_mul, mul_pow]
    ring
  intro i _ hne
  rw [if_neg hne, mul_zero]

/-- Permute the two exponents simultaneously in rows and columns. -/
def swapExponents (d : ℕ) : Idx d ≃ Idx d where
  toFun i := ⟨(i.val.2, i.val.1), (Nat.add_comm _ _).trans_le i.property⟩
  invFun i := ⟨(i.val.2, i.val.1), (Nat.add_comm _ _).trans_le i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def shearSecond (d : ℕ) (hp : p ≤ 1) (c : ℝ) : Matrix (Idx d) (Idx d) ℝ :=
  (shearMatrix d hp c).submatrix (swapExponents d) (swapExponents d)

theorem shearSecond_det (d : ℕ) (hp : p ≤ 1) (c : ℝ) : (shearSecond d hp c).det = 1 := by
  rw [shearSecond, det_submatrix_equiv_self, shear_det]

theorem mon_shearSecond (d : ℕ) (hp : p ≤ 1) (c X Y : ℝ) :
    mon d X Y ᵥ* shearSecond d hp c = mon d X (Y + c * X^p) := by
  have he (x y : ℝ) : mon d x y ∘ (swapExponents d) = mon d y x := by
    funext j
    simp [mon, swapExponents, mul_comm]
  have hs : mon d X Y ∘ (swapExponents d).symm = mon d Y X := he X Y
  rw [shearSecond, submatrix_vecMul_equiv, hs, mon_shear, he]

/-- Pull back ordinary coefficients by the affine translation and two shears
of §3.1. The determinant is exactly one for every total-degree cutoff d. -/
theorem exists_affine_change (d : ℕ) (X₀ Y₀ σ γ : ℝ) :
    ∃ G : Matrix (Idx d) (Idx d) ℝ, (∀ X Y : ℝ,
      mon d X Y ᵥ* G = mon d (X-X₀+γ*(Y-Y₀-σ*(X-X₀))) (Y-Y₀-σ*(X-X₀))) ∧
      G.det = 1 := by
  refine ⟨shearMatrix d (Nat.zero_le 1) (-X₀) * shearSecond d (Nat.zero_le 1) (-Y₀) *
    shearSecond d (le_refl 1) (-σ) * shearMatrix d (le_refl 1) γ, ?_, ?_⟩
  · intro X Y
    simp only [← vecMul_vecMul, mon_shear, mon_shearSecond, pow_zero, pow_one, mul_one,
      neg_mul, sub_eq_add_neg]
  · simp only [det_mul, shear_det, shearSecond_det, one_mul]

end ConvexGraph.Packing
