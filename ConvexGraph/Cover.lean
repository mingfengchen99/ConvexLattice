import ConvexGraph.RowBound
import ConvexGraph.SelectRows
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# §3.3. A common polynomial for an entire group

A uniform bound on the adapted monomials and a small volume factor force
every maximal square determinant to vanish. Row selection then yields one
rational relation valid on the full group. No lower bound on its size is needed.
-/

noncomputable section
namespace ConvexGraph.Packing

open ConvexGraph.Adapted Matrix

/-- The determinant estimate, with an explicit factorial constant. -/
theorem frame_eval_det_zero (F : Frame) (D : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (X Y : Idx D → ℤ) (ht : ∀ i, F.InTube b (X i) (Y i))
    (hp : 0 < volumeFactor D F.u F.v)
    (hs : (Nat.factorial (dim D) : ℝ) * (b ^ D) ^ dim D * volumeFactor D F.u F.v < 1) :
    (evalMatrix D X Y).det = 0 := by
  let A := evalMatrix D X Y
  have hd : |(A.map (Int.castRingHom ℝ) * F.G D).det| ≤
      Nat.factorial (Fintype.card (Idx D)) • (b ^ D) ^ Fintype.card (Idx D) :=
    Matrix.det_le (abv := AbsoluteValue.abs) (eval_entry_bound F D hb ht)
  rw [nsmul_eq_mul, card_idx_dim, det_mul, abs_mul, F.volume, ← div_eq_mul_inv,
    div_le_iff₀ hp, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hd
  by_contra hn
  have hm : (1:ℝ) ≤ |(Int.castRingHom ℝ) A.det| := by
    change (1:ℝ) ≤ |(A.det : ℝ)|
    exact_mod_cast Int.one_le_abs hn
  exact hs.not_ge (hm.trans hd)

variable {ι : Type*} [Finite ι]

theorem frame_relation_rat (F : Frame) (D : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (X Y : ι → ℤ) (ht : ∀ i, F.InTube b (X i) (Y i))
    (hp : 0 < volumeFactor D F.u F.v)
    (hs : (Nat.factorial (dim D) : ℝ) * (b ^ D) ^ dim D * volumeFactor D F.u F.v < 1) :
    ∃ c : Idx D → ℚ, c ≠ 0 ∧ (evalMatrix D X Y).map (Int.castRingHom ℚ) *ᵥ c = 0 := by
  let A := (evalMatrix D X Y).map (Int.castRingHom ℚ)
  by_contra! h
  have hinj : Function.Injective A.mulVecLin := by
    intro x y heq
    by_contra hne
    apply h (x - y) (sub_ne_zero.mpr hne)
    change A.mulVecLin (x-y) = 0
    rw [map_sub, heq, sub_self]
  have hr : A.rank = Fintype.card (Idx D) := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  obtain ⟨f, hf⟩ := select_rows_of_rank hr
  have hu := (isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp hf)
  have he := frame_eval_det_zero F D hb (X ∘ f) (Y ∘ f) (fun i => ht (f i)) hp hs
  have hz := congrArg (Int.castRingHom ℚ) he
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_zero] at hz
  exact hu.ne_zero hz

/-- A rational polynomial, ready for the irreducible-factor argument. -/
theorem frame_cover_rat (F : Frame) (D : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (X Y : ι → ℤ) (ht : ∀ i, F.InTube b (X i) (Y i))
    (hp : 0 < volumeFactor D F.u F.v)
    (hs : (Nat.factorial (dim D) : ℝ) * (b ^ D) ^ dim D * volumeFactor D F.u F.v < 1) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
      ∀ i, MvPolynomial.eval ![(X i : ℚ), (Y i : ℚ)] Q = 0 := by
  obtain ⟨c, hc, he⟩ := frame_relation_rat F D hb X Y ht hp hs
  refine ⟨toPoly c, ?_, totalDegree_toPoly _, ?_⟩
  · intro h
    exact hc (toPoly_injective D (h.trans (toPoly_zero ℚ D).symm))
  · intro i
    rw [eval_toPoly]
    simpa [evalMatrix, mulVec, dotProduct, mon] using congrFun he i

/-- Clearing a common denominator gives an integer polynomial of degree at most
`D` vanishing on the whole group. -/
theorem frame_cover (F : Frame) (D : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (X Y : ι → ℤ) (ht : ∀ i, F.InTube b (X i) (Y i))
    (hp : 0 < volumeFactor D F.u F.v)
    (hs : (Nat.factorial (dim D) : ℝ) * (b ^ D) ^ dim D * volumeFactor D F.u F.v < 1) :
    ∃ φ : Idx D → ℤ, φ ≠ 0 ∧ ∀ i, mon D (X i) (Y i) ⬝ᵥ φ = 0 := by
  obtain ⟨c, hc, he⟩ := frame_relation_rat F D hb X Y ht hp hs
  obtain ⟨⟨a, ha⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  choose z hz using h
  have hz' : (Int.castRingHom ℚ) ∘ z = (a : ℚ) • c := by
    funext j
    have := hz j
    rw [Subtype.coe_mk, Algebra.smul_def] at this
    exact this
  refine ⟨z, ?_, ?_⟩
  · intro hzero
    apply hc
    funext j
    have hq := congrFun hz'.symm j
    rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hzero, Pi.zero_apply, map_zero] at hq
    exact (mul_eq_zero.mp hq).resolve_left (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero ha))
  · intro i
    change (evalMatrix D X Y *ᵥ z) i = 0
    apply Int.cast_injective (α := ℚ)
    change (Int.castRingHom ℚ) _ = (Int.castRingHom ℚ) 0
    rw [RingHom.map_mulVec, hz', Matrix.mulVec_smul, he, smul_zero, Pi.zero_apply, map_zero]

end ConvexGraph.Packing
