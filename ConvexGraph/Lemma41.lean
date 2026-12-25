import ConvexGraph.FrameBound
import ConvexGraph.Affine
import ConvexGraph.AdaptedChange

/-!
# Lemma 4.1. Coefficient packing in the sheared parabolic tube

All scaling and coordinate changes are constructed here. The final theorem
requires no hypotheses about ranks, matrices, volumes or compactness.
-/
noncomputable section

open Matrix ConvexGraph.Adapted

namespace ConvexGraph.Packing

/-- Geometric parameters of one group. In the paper q = a h², E = a P².
The centre is allowed to be real. -/
structure Tube where
  X₀ : ℝ
  Y₀ : ℝ
  σ : ℝ
  γ : ℝ
  h : ℝ
  q : ℝ
  P : ℝ
  q_pos : 0 < q
  P_pos : 0 < P
  P_le : P ≤ h

namespace Tube

variable (T : Tube)

theorem h_pos : 0 < T.h := T.P_pos.trans_le T.P_le

def v (X Y : ℝ) : ℝ := Y - T.Y₀ - T.σ * (X - T.X₀)
def u (X Y : ℝ) : ℝ := X - T.X₀ + T.γ * T.v X Y

def U (X Y : ℝ) : ℝ := T.u X Y / T.h
def V (X Y : ℝ) : ℝ := T.v X Y / T.q
def δ : ℝ := (T.P / T.h)^2
def z (X Y : ℝ) : ℝ := (T.V X Y - (T.U X Y)^2) / T.δ

theorem delta_pos : 0 < T.δ := pow_pos (div_pos T.P_pos T.h_pos) _
theorem delta_le_one : T.δ ≤ 1 := by
  exact pow_le_one₀ (div_pos T.P_pos T.h_pos).le ((div_le_one T.h_pos).mpr T.P_le)

theorem relation (X Y : ℝ) : T.U X Y ^ 2 = T.V X Y - T.δ * T.z X Y := by
  rw [z, mul_div_cancel₀ _ T.delta_pos.ne', sub_sub_cancel]

/-- Convert the normalized variable back to the original parabolic error. -/
theorem z_eq (X Y : ℝ) :
    T.z X Y = (T.v X Y - T.q / T.h^2 * (T.u X Y)^2) / (T.q / T.h^2 * T.P^2) := by
  have hh := T.h_pos
  have hq := T.q_pos
  have hp := T.P_pos
  unfold z V U δ
  field_simp

/-- Two inequalities in unnormalized physical coordinates. -/
def Contains (b : ℝ) (X Y : ℤ) : Prop :=
  |T.u X Y| ≤ b * T.h ∧
  |T.v X Y - T.q / T.h^2 * (T.u X Y)^2| ≤ T.q / T.h^2 * T.P^2

/-- Lemma 3.1 after translation and both determinant-one shears. -/
theorem basis_change (d : ℕ) :
    ∃ G : Matrix (Idx d) (Idx d) ℝ,
      (∀ X Y, mon d X Y ᵥ* G = adapted d (T.U X Y) (T.V X Y) (T.z X Y)) ∧
      |G.det| = (volumeFactor d (T.q*T.P) (T.h/T.P))⁻¹ := by
  obtain ⟨L, hl, hdet⟩ := exists_affine_change d T.X₀ T.Y₀ T.σ T.γ
  obtain ⟨G, hg, hd⟩ := exists_adapted_change d T.h_pos T.q_pos T.P_pos
  refine ⟨L * G, ?_, ?_⟩
  · intro X Y
    rw [← vecMul_vecMul, hl, hg]
    rfl
  · rw [det_mul, hdet, one_mul, hd]

def frame : Frame where
  U := T.U
  V := T.V
  z := T.z
  δ := T.δ
  u := T.q * T.P
  v := T.h / T.P
  delta_mem := ⟨T.delta_pos.le, T.delta_le_one⟩
  rel := T.relation
  G d := (T.basis_change d).choose
  eval d := (T.basis_change d).choose_spec.1
  volume d := (T.basis_change d).choose_spec.2

theorem inTube {b : ℝ} (hb : 1 ≤ b) {X Y : ℤ} (h : T.Contains b X Y) :
    T.frame.InTube (b^2+1) X Y := by
  have hh := T.h_pos
  have hq := T.q_pos
  have hp := T.P_pos
  have hu : |T.U X Y| ≤ b := by
    rw [U, abs_div, abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr h.1
  have hz : |T.z X Y| ≤ 1 := by
    have hE : 0 < T.q / T.h^2 * T.P^2 := by positivity
    rw [T.z_eq, abs_div, abs_of_pos hE, div_le_one hE]
    exact h.2
  refine ⟨hu.trans (by nlinarith), ?_, hz⟩
  change |T.V X Y| ≤ _
  rw [← sub_add_cancel (T.V X Y) (T.δ * T.z X Y), ← T.relation]
  refine (abs_add_le _ _).trans ?_
  rw [abs_pow, abs_mul, abs_of_pos T.delta_pos]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hu 2)
    (mul_le_one₀ T.delta_le_one (abs_nonneg _) hz)

theorem scales {b N : ℝ} (hb : 1 ≤ b) (hN : 1 ≤ N)
    (hu : T.q * T.P ≤ 1) (hv : T.h / T.P ≤ b * N) :
    T.frame.Scales (b^2+1) N := by
  refine ⟨mul_pos T.q_pos T.P_pos, hu, (one_le_div T.P_pos).mpr T.P_le, ?_⟩
  exact hv.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))

/-- The adapted coefficient vector is specified by an identity on all of ℝ². -/
def Expands {e : ℕ} (φ : Idx e → ℤ) (c : Idx e → ℝ) : Prop :=
  ∀ x y : ℝ, adapted e (T.U x y) (T.V x y) (T.z x y) ⬝ᵥ c =
    mon e x y ⬝ᵥ ((Int.castRingHom ℝ) ∘ φ)

end Tube

/-- **Lemma 4.1** (coefficient bound). With b fixed, both the threshold j₀ and
the implicit constant K are uniform in e, j, N, the tube, the integral points
and the polynomial. Irreducibility is required only over ℚ.

The last factor (qP)^e equals the paper's ((qP)^2)^(e/2). -/
theorem lemma_4_1 (D : ℕ) {η b : ℝ} (hη : 0 < η) (hb : 1 ≤ b) :
    ∃ (j₀ : ℕ) (K : ℝ), D < j₀ ∧ 0 < K ∧
      ∀ j ≥ j₀, ∀ e ≤ D, ∀ (T : Tube) (N : ℝ) (φ : Idx e → ℤ)
        {ι : Type*} [Fintype ι] (X Y : ι → ℤ),
        1 ≤ N → T.q * T.P ≤ 1 → T.h / T.P ≤ b * N →
        Primitive φ → Irreducible (toPoly (fun i => (φ i : ℚ))) →
        (toPoly (fun i => (φ i : ℚ))).totalDegree = e →
        Function.Injective X → e * j < Fintype.card ι →
        (∀ i, mon e (X i) (Y i) ⬝ᵥ φ = 0) →
        (∀ i, T.Contains b (X i) (Y i)) →
        (∃! c, T.Expands φ c) ∧
        ∀ c, T.Expands φ c → ‖c‖ ≤ K * (N ^ η * (T.q*T.P) ^ e) := by
  obtain ⟨j₀, K, hj₀, hK, h⟩ :=
    frame_coefficient_bound D hη (show 1 ≤ b^2 + 1 by nlinarith)
  refine ⟨j₀, K, hj₀, hK, ?_⟩
  intro j hj e he T N φ ι inst X Y hN hu hv hp hirr hdeg hx hm hvan ht
  have hs := T.scales hb hN hu hv
  exact ⟨T.frame.existsUnique_expansion hs φ,
    h j hj e he T.frame N φ X Y hN hs hp hirr hdeg hx hm hvan
      (fun i => T.inTube hb (ht i))⟩


/-- Paper notation, with the factor K = (qP)² and one estimate per coefficient. -/
theorem lemma_4_1_coefficients (D : ℕ) {η b : ℝ} (hη : 0 < η) (hb : 1 ≤ b) :
    ∃ (j₀ : ℕ) (C : ℝ), D < j₀ ∧ 0 < C ∧
      ∀ j ≥ j₀, ∀ e ≤ D, ∀ (T : Tube) (N : ℝ) (φ : Idx e → ℤ)
        {ι : Type*} [Fintype ι] (X Y : ι → ℤ),
        1 ≤ N → T.q * T.P ≤ 1 → T.h / T.P ≤ b * N →
        Primitive φ → Irreducible (toPoly (fun i => (φ i : ℚ))) →
        (toPoly (fun i => (φ i : ℚ))).totalDegree = e →
        Function.Injective X → e * j < Fintype.card ι →
        (∀ i, mon e (X i) (Y i) ⬝ᵥ φ = 0) →
        (∀ i, T.Contains b (X i) (Y i)) →
        ∃! c, T.Expands φ c ∧
          ∀ i, |c i| ≤ C * N ^ η * ((T.q*T.P)^2) ^ ((e : ℝ)/2) := by
  obtain ⟨j₀,C,hj₀,hC,h⟩ := lemma_4_1 D hη hb
  refine ⟨j₀,C,hj₀,hC,?_⟩
  intro j hj e he T N φ ι inst X Y hN hu hv hp hirr hdeg hx hm hvan ht
  obtain ⟨⟨c,hc,huniq⟩,hbound⟩ := h j hj e he T N φ X Y hN hu hv hp hirr hdeg hx hm hvan ht
  refine ⟨c,⟨hc,?_⟩,fun d hd => huniq d hd.1⟩
  intro i
  have hqp := (mul_pos T.q_pos T.P_pos).le
  rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg _), Real.sqrt_sq hqp, Real.rpow_natCast,
    mul_assoc, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm c i).trans (hbound c hc)

end ConvexGraph.Packing
