import ConvexGraph.MatrixBound
import ConvexGraph.Volume
import ConvexGraph.Coordinates

/-!
# Lemma 4.1 on independent evaluation rows

An adapted frame is the output required from §3, including the determinant
identity of Lemma 3.1. No coefficient bound is included in its definition.
-/

noncomputable section

open Set Matrix
open ConvexGraph.Adapted

namespace ConvexGraph.Packing

/-- u = qP, v = h/P. The functions U,V,z are normalized coordinates on
the entire affine plane. G sends adapted coefficients to ordinary ones. -/
structure Frame where
  U : ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  δ : ℝ
  u : ℝ
  v : ℝ
  delta_mem : δ ∈ Icc (0 : ℝ) 1
  rel : ∀ X Y, U X Y ^ 2 = V X Y - δ * z X Y
  G : ∀ t : ℕ, Matrix (Idx t) (Idx t) ℝ
  eval : ∀ (t : ℕ) X Y, mon t X Y ᵥ* G t = adapted t (U X Y) (V X Y) (z X Y)
  volume : ∀ t, |(G t).det| = (volumeFactor t u v)⁻¹

/-- Bounds supplied by the tube estimate at a single integer point. -/
def Frame.InTube (F : Frame) (b : ℝ) (X Y : ℤ) : Prop :=
  |F.U X Y| ≤ b ∧ |F.V X Y| ≤ b ∧ |F.z X Y| ≤ 1

/-- Conditions on the scales, independent of the selected points. -/
def Frame.Scales (F : Frame) (b N : ℝ) : Prop :=
  0 < F.u ∧ F.u ≤ 1 ∧ 1 ≤ F.v ∧ F.v ≤ b * N

def evalMatrix {ι : Type*} (t : ℕ) (X Y : ι → ℤ) : Matrix ι (Idx t) ℤ :=
  Matrix.of fun i => mon t (X i) (Y i)

theorem eval_entry_bound {ι : Type*} (F : Frame) (t : ℕ) {b : ℝ} (hb : 1 ≤ b)
    {X Y : ι → ℤ} (h : ∀ i, F.InTube b (X i) (Y i)) (i : ι) (j : Idx t) :
    |((evalMatrix t X Y).map (Int.castRingHom ℝ) * F.G t) i j| ≤ b ^ t := by
  have he : (evalMatrix t X Y).map (Int.castRingHom ℝ) =
      Matrix.of (fun i => mon t (X i : ℝ) (Y i : ℝ)) := by
    ext a r
    simp [evalMatrix, mon]
  rw [he]
  change |(mon t (X i : ℝ) (Y i : ℝ) ᵥ* F.G t) j| ≤ _
  rw [F.eval, adapted, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  obtain ⟨hu, hv, hz⟩ := h i
  have hz' := pow_le_pow_left₀ (abs_nonneg _) hz (j.val.1 / 2)
  rw [one_pow] at hz'
  have hu' := pow_le_pow_left₀ (abs_nonneg _) hu (j.val.1 % 2)
  have hv' := pow_le_pow_left₀ (abs_nonneg _) hv j.val.2
  have hb' := zero_lt_one.trans_le hb
  calc
    _ ≤ 1 * b ^ (j.val.1 % 2) * b ^ j.val.2 :=
      mul_le_mul (mul_le_mul hz' hu' (by positivity) zero_le_one) hv' (by positivity)
        (by positivity)
    _ ≤ b ^ t := by
      rw [one_mul, ← pow_add]
      exact pow_le_pow_right₀ hb ((Nat.add_le_add_right (Nat.mod_le _ _) _).trans j.property)

/-- An estimate at a single factor degree e and auxiliary degree j=e+d. -/
def RowEstimate (e d : ℕ) (b η K : ℝ) : Prop :=
  ∀ (F : Frame) (N : ℝ) (φ : Idx e → ℤ) (c : Idx e → ℝ)
    (X Y : Rows e d → ℤ),
    1 ≤ N → F.Scales b N → Primitive φ →
    F.G e *ᵥ c = (Int.castRingHom ℝ) ∘ φ →
    (∀ i, mon e (X i) (Y i) ⬝ᵥ φ = 0) →
    (∀ i, F.InTube b (X i) (Y i)) →
    Function.Surjective ((evalMatrix (e+d) X Y).map (Int.castRingHom ℚ)).mulVec →
    ‖c‖ ≤ K * (N ^ η * F.u ^ e)

/-- No dependence of K on the individual matrix, polynomial, scale or point set. -/
theorem row_estimate (e d : ℕ) {b η : ℝ} (hb : 1 ≤ b)
    (hdeg : (↑(e * (e+d+1)) : ℝ) ≤ η * (dim d : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ RowEstimate e d b η K := by
  obtain ⟨K, hK, hpack⟩ := adapted_packing e d (b ^ (e+d))
  refine ⟨max 1 (K * b ^ (e * (e+d+1))), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro F N φ c X Y hN hs hφ hc hvan htube hrank
  have he := change_basis_mul F.U F.V F.z F.δ F.rel _ _ _
    (F.eval (e+d)) (F.eval e) (F.eval d) c
  rw [hc, ← map_ordinaryMul] at he
  have hw := hpack (evalMatrix (e+d) X Y) φ (F.G (e+d)) (F.G d) c F.δ F.delta_mem
    (eval_mul_eq_zero X Y φ d hvan) hrank hφ he (eval_entry_bound F (e+d) hb htube)
  rw [F.volume, F.volume] at hw
  obtain ⟨hu, hu', hv, hv'⟩ := hs
  exact coefficient_of_volume e d hu hu' hv hv' hb hN hK hdeg hw

/-- Uniform in e. A single j and a single K work for every factor of
degree at most D. -/
theorem uniform_row_estimate (D : ℕ) {η b : ℝ} (hη : 0 < η) (hb : 1 ≤ b) :
    ∃ (j : ℕ) (K : ℝ), D < j ∧ 0 < K ∧ ∀ e ≤ D, RowEstimate e (j-e) b η K := by
  obtain ⟨j, hj, hj'⟩ := exists_degree D η hη
  have he (e : Fin (D+1)) : ∃ K : ℝ, 0 < K ∧ RowEstimate e (j-e.val) b η K := by
    apply row_estimate _ _ hb
    rw [Nat.add_sub_of_le (by omega : e.val ≤ j)]
    exact hj' e (by omega)
  choose C hC hC' using he
  obtain ⟨K, hK⟩ := Finite.exists_le C
  refine ⟨j, K, hj, (hC ⟨0, by omega⟩).trans_le (hK _), ?_⟩
  intro e he F N φ c X Y hN hs hφ hc hvan htube hrank
  let i : Fin (D+1) := ⟨e, by omega⟩
  have hn := zero_lt_one.trans_le hN
  have hu := hs.1
  exact (hC' i F N φ c X Y hN hs hφ hc hvan htube hrank).trans
    (mul_le_mul_of_nonneg_right (hK i) (by positivity))

end ConvexGraph.Packing
