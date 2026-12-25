import ConvexGraph.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# §4.1–4.2  Integral comparison by completing columns

The only arithmetic hypothesis on the multiplication matrix is full column
rank modulo every prime. There is no choice of minor in the conclusion.
-/
noncomputable section

open Matrix Module

namespace ConvexGraph.Packing

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

section Field
variable {K : Type*} [Field K]

theorem left_inverse {B : Matrix (m ⊕ k) k K} (hB : Function.Injective B.mulVec) :
    ∃ L : Matrix k (m ⊕ k) K, L * B = 1 := by
  obtain ⟨l, hl⟩ := (toLin' B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hB)
  refine ⟨LinearMap.toMatrix' l, ?_⟩
  apply toLin'.injective
  rw [toLin'_mul, toLin'_one, toLin'_toMatrix', hl]

/-- Extend an injective rectangular matrix to a nonsingular square matrix
by inserting columns on the left. The complement is the kernel of a left inverse. -/
theorem complete_columns {B : Matrix (m ⊕ k) k K} (hB : Function.Injective B.mulVec) :
    ∃ T : Matrix (m ⊕ k) m K, (fromCols T B).det ≠ 0 := by
  obtain ⟨L, hL⟩ := left_inverse hB
  have hs : Function.Surjective L.mulVecLin :=
    mulVec_surjective_iff_exists_right_inverse.mpr ⟨B, hL⟩
  have hdim := L.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi, finrank_pi,
    Fintype.card_sum] at hdim
  let e : (m → K) ≃ₗ[K] LinearMap.ker L.mulVecLin :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi]; omega)
  let t := (LinearMap.ker L.mulVecLin).subtype.comp e.toLinearMap
  let T := LinearMap.toMatrix' t
  have hT (x : m → K) : T *ᵥ x = (e x).val := LinearMap.toMatrix'_mulVec t _
  have hLT (x : m → K) : L *ᵥ T *ᵥ x = 0 := by
    rw [hT]
    exact (e x).property
  refine ⟨T, ?_⟩
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y he
  rw [fromCols_mulVec, fromCols_mulVec] at he
  have hr := congrArg L.mulVec he
  simp only [mulVec_add, hLT, zero_add, mulVec_mulVec, hL, one_mulVec] at hr
  rw [hr] at he
  have hl := add_right_cancel he
  rw [hT, hT] at hl
  have hl' := e.injective (Subtype.ext hl)
  funext i
  cases i with
  | inl a => exact congrFun hl' a
  | inr b => exact congrFun hr b

end Field

/-- Primitive column lattice, in the form needed in Lemma 4.2. -/
def PrimitiveCols (B : Matrix (m ⊕ k) k ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → Function.Injective (B.map (Int.castRingHom (ZMod p))).mulVec

theorem primitive_completion {B : Matrix (m ⊕ k) k ℤ} (hB : PrimitiveCols B)
    (p : ℕ) (hp : p.Prime) :
    ∃ T : Matrix (m ⊕ k) m ℤ, ¬ (p : ℤ) ∣ (fromCols T B).det := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, hT⟩ := complete_columns (hB p hp)
  let U := T.map (fun x => (x.val : ℤ))
  have hu : U.map (Int.castRingHom (ZMod p)) = T := by
    ext i j
    simp [U]
  refine ⟨U, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod p)) _ ≠ 0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, fromCols_map, hu]
  exact hT

theorem primitive_injective_rat {B : Matrix (m ⊕ k) k ℤ} (hB : PrimitiveCols B) :
    Function.Injective (B.map (Int.castRingHom ℚ)).mulVec := by
  obtain ⟨T, ht⟩ := primitive_completion hB 2 Nat.prime_two
  have hne : (fromCols T B).det ≠ 0 := fun h => ht (h ▸ dvd_zero _)
  have hc : (Int.castRingHom ℚ) (fromCols T B).det ≠ 0 := Int.cast_ne_zero.mpr hne
  rw [RingHom.map_det, RingHom.mapMatrix_apply, fromCols_map,
    ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit] at hc
  intro x y h
  have he : Sum.elim (0 : m → ℚ) x = Sum.elim (0 : m → ℚ) y := by
    apply hc
    rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, h]
  exact funext fun i => congrFun he (.inr i)

/-- The determinant multiplier is a nonzero integer. -/
theorem integral_multiplier {A : Matrix m (m ⊕ k) ℤ} {B : Matrix (m ⊕ k) k ℤ}
    (hAB : A * B = 0) (hA : Function.Surjective (A.map (Int.castRingHom ℚ)).mulVec)
    (hB : PrimitiveCols B) :
    ∃ L : Matrix k (m ⊕ k) ℚ, L * B.map (Int.castRingHom ℚ) = 1 ∧
      ∃ z : ℤ, z ≠ 0 ∧ (fromRows (A.map (Int.castRingHom ℚ)) L).det = (z : ℚ) := by
  let f := Int.castRingHom ℚ
  obtain ⟨L, hL⟩ := left_inverse (primitive_injective_rat hB)
  obtain ⟨V, hV⟩ := mulVec_surjective_iff_exists_right_inverse.mp hA
  have h0 : A.map f * B.map f = 0 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_zero _ (map_zero f)]
  have hn := left_ne_zero_of_mul_eq_one (det_completion_unit _ L V _ h0 hL hV)
  obtain ⟨z, hz⟩ := integral_of_prime_tests (fromRows (A.map f) L).det (by
    intro p hp
    obtain ⟨T, hT⟩ := primitive_completion hB p hp
    refine ⟨(A * T).det, (fromCols T B).det, hT, ?_⟩
    change _ * f _ = f _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, fromCols_map, RingHom.map_det,
      RingHom.mapMatrix_apply, Matrix.map_mul, det_completion _ L _ _ h0, hL, det_one, mul_one])
  exact ⟨L, hL, z, fun he => hn (hz.symm.trans (by simp [he])), hz.symm⟩

theorem map_rat_real {i j : Type*} (A : Matrix i j ℤ) :
    (A.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) = A.map (Int.castRingHom ℝ) := by
  ext a b
  simp

/-- §4.2 after both changes of basis. -/
theorem det_comparison {A : Matrix m (m ⊕ k) ℤ} {B : Matrix (m ⊕ k) k ℤ}
    (hAB : A * B = 0) (hA : Function.Surjective (A.map (Int.castRingHom ℚ)).mulVec)
    (hB : PrimitiveCols B)
    {G : Matrix (m ⊕ k) (m ⊕ k) ℝ} {E : Matrix k k ℝ} {C : Matrix (m ⊕ k) k ℝ}
    (hGC : G * C = B.map (Int.castRingHom ℝ) * E) (T : Matrix (m ⊕ k) m ℝ) :
    |G.det| * |(fromCols T C).det| ≤
      |(A.map (Int.castRingHom ℝ) * G * T).det| * |E.det| := by
  obtain ⟨L, hL, z, hz, he⟩ := integral_multiplier hAB hA hB
  have hl := congrArg (fun x : Matrix k k ℚ => x.map (Rat.castHom ℝ)) hL
  simp only [Matrix.map_mul, map_rat_real, Matrix.map_one _ (map_zero _) (map_one _)] at hl
  have hd := congrArg (Rat.castHom ℝ) he
  rw [RingHom.map_det, RingHom.mapMatrix_apply, fromRows_map, map_rat_real, map_intCast] at hd
  have h0 : A.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) = 0 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_zero _ (map_zero _)]
  have hid := det_adapted _ _ T _ _ _ _ h0 hl hGC
  rw [hd, mul_assoc] at hid
  have hz' : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |z| from Int.one_le_abs hz)
  rw [← abs_mul, ← abs_mul, ← hid, abs_mul (z : ℝ)]
  exact le_mul_of_one_le_left (by positivity) hz'

end ConvexGraph.Packing
