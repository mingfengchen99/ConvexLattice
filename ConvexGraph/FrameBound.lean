import ConvexGraph.RowBound
import ConvexGraph.Rank

/-!
# §4.1–4.3  Coefficient bound with §3 packaged as a frame

The input consists of integer points on a primitive irreducible curve,
not a rank hypothesis. The auxiliary degree and constant are chosen before
the points. This file is also useful for versions with other local models.
-/

noncomputable section

open Matrix ConvexGraph.Adapted

namespace ConvexGraph.Packing

/-- Equality as polynomial functions on the plane, not just at the selected points. -/
def Frame.Expands (F : Frame) {e : ℕ} (φ : Idx e → ℤ) (c : Idx e → ℝ) : Prop :=
  ∀ x y : ℝ, adapted e (F.U x y) (F.V x y) (F.z x y) ⬝ᵥ c =
    mon e x y ⬝ᵥ ((Int.castRingHom ℝ) ∘ φ)

theorem Frame.expands_iff (F : Frame) {e : ℕ} {φ : Idx e → ℤ} {c : Idx e → ℝ} :
    F.Expands φ c ↔ F.G e *ᵥ c = (Int.castRingHom ℝ) ∘ φ := by
  constructor
  · intro h
    apply coeff_eq_of_eval_eq
    intro x y
    rw [dotProduct_mulVec, F.eval]
    exact h x y
  · intro h x y
    rw [← F.eval, ← dotProduct_mulVec, h]

theorem Frame.existsUnique_expansion (F : Frame) {N b : ℝ} (hs : F.Scales b N)
    {e : ℕ} (φ : Idx e → ℤ) : ∃! c, F.Expands φ c := by
  have hp := volume_pos e hs.1 (zero_lt_one.trans_le hs.2.2.1)
  have hn : (F.G e).det ≠ 0 := by
    apply abs_pos.mp
    rw [F.volume]
    exact inv_pos.mpr hp
  have hu := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.mpr hu ((Int.castRingHom ℝ) ∘ φ)
  exact ⟨c, F.expands_iff.mpr hc, fun y hy =>
    mulVec_injective_iff_isUnit.mpr hu ((F.expands_iff.mp hy).trans hc.symm)⟩

/-- Lemma 4.1 with the determinant formula and coordinates supplied by a frame.
One j₀ works for every j ≥ j₀, by applying the estimate at degree j₀. -/
theorem frame_coefficient_bound (D : ℕ) {η b : ℝ} (hη : 0 < η) (hb : 1 ≤ b) :
    ∃ (j₀ : ℕ) (K : ℝ), D < j₀ ∧ 0 < K ∧
      ∀ j ≥ j₀, ∀ e ≤ D, ∀ (F : Frame) (N : ℝ) (φ : Idx e → ℤ)
        {ι : Type*} [Fintype ι] (X Y : ι → ℤ),
        1 ≤ N → F.Scales b N → Primitive φ →
        Irreducible (toPoly (fun i => (φ i : ℚ))) →
        (toPoly (fun i => (φ i : ℚ))).totalDegree = e →
        Function.Injective X → e * j < Fintype.card ι →
        (∀ i, mon e (X i) (Y i) ⬝ᵥ φ = 0) →
        (∀ i, F.InTube b (X i) (Y i)) →
        ∀ c, F.Expands φ c → ‖c‖ ≤ K * (N ^ η * F.u ^ e) := by
  obtain ⟨j₀, K, hj₀, hK, hr⟩ := uniform_row_estimate D hη hb
  refine ⟨j₀, K, hj₀, hK, ?_⟩
  intro j hj e he F N φ ι inst X Y hN hs hp hirr hdeg hx hm hv ht c hc
  have hn : e * (e + (j₀-e)) < Fintype.card ι := by
    rw [Nat.add_sub_of_le (by omega : e ≤ j₀)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left e hj) hm
  obtain ⟨f, _, hf⟩ := select_eval_rows e (j₀-e) φ X Y hirr hdeg hx hv hn
  exact hr e he F N φ c (X ∘ f) (Y ∘ f) hN hs hp (F.expands_iff.mp hc)
    (fun i => hv (f i)) (fun i => ht (f i)) hf

end ConvexGraph.Packing
