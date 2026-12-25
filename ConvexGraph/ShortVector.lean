import ConvexGraph.Planar
import ConvexGraph.Detect

/-!
# §5. From a nonzero leading form to a short direction

The factor N^η is allowed in both output bounds. Thus, for the lower bound on
the larger basis vector, x^e ≤ x on [0,1] suffices for every degree e ≥ 1.
-/

noncomputable section

open ConvexGraph.Adapted

namespace ConvexGraph.Packing

namespace Tube

variable (T : Tube)

theorem size_grid {r s u v : ℤ} {D a b : ℕ} (hm : T.size r s ≤ T.size u v)
    (ha : a ≤ D) (hb : b ≤ D) :
    T.size ((a : ℤ) * r + b * u) ((a : ℤ) * s + b * v) ≤
      2 * D * T.size u v := by
  have ha' := T.size_add_mul 0 0 r s a
  have hz : T.size 0 0 = 0 := by simp [size]
  rw [zero_add, zero_add, hz, zero_add, Int.cast_natCast, Nat.abs_cast] at ha'
  refine (T.size_add_mul _ _ u v b).trans ?_
  rw [Int.cast_natCast, Nat.abs_cast]
  have h := T.size_nonneg u v
  calc
    _ ≤ (D : ℝ) * T.size u v + D * T.size u v :=
      add_le_add (ha'.trans (mul_le_mul (by exact_mod_cast ha) hm
        (T.size_nonneg r s) (by positivity)))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) h)
    _ = _ := by ring

/-- Uniform loss for the leading form bound. -/
def loss (D : ℕ) (K : ℝ) : ℝ := ((dim D : ℝ) * K + 1) * (2 * D)

theorem loss_pos {D : ℕ} {K : ℝ} (hD : 0 < D) (hK : 0 < K) : 0 < loss D K := by
  unfold loss
  positivity

theorem second_size_bound {D e : ℕ} {K M : ℝ} {φ : Idx e → ℤ}
    (hK : 0 < K) (hM : 1 ≤ M) (he : 0 < e) (heD : e ≤ D)
    (hdeg : (toPoly (fun i => (φ i : ℚ))).totalDegree = e)
    (hbound : ∀ r s : ℤ, |(leadingValue φ r s : ℝ)| ≤
      (dim e : ℝ) * K * M * T.size r s ^ e)
    {r s u v : ℤ} (hdet : r*v-s*u ≠ 0) (hm : T.size r s ≤ T.size u v) :
    1 ≤ loss D K * M * T.size u v := by
  obtain ⟨a,b,ha,hb,hne⟩ := detect_leading he hdeg hdet
  let R := (a : ℤ) * r + b * u
  let S := (a : ℤ) * s + b * v
  let x := T.size R S
  have hx : 0 ≤ x := T.size_nonneg _ _
  have hx' : x ≤ 2 * D * T.size u v := T.size_grid hm (ha.trans heD) (hb.trans heD)
  have hlo : 1 ≤ |(leadingValue φ R S : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hpow : 1 ≤ (dim e : ℝ) * K * M * x ^ e := hlo.trans (hbound R S)
  have hm' := zero_lt_one.trans_le hM
  have hc : 1 ≤ (dim D : ℝ) * K + 1 := by
    exact le_add_of_nonneg_left (by positivity)
  have hlin : 1 ≤ ((dim D : ℝ) * K + 1) * M * x := by
    rcases le_total x 1 with h | h
    · have hdim : (dim e : ℝ) ≤ dim D := by exact_mod_cast dim_mono heD
      have hk := (mul_le_mul_of_nonneg_right hdim hK.le).trans (le_add_of_nonneg_right zero_le_one)
      have hxp : x ^ e ≤ x := by
        simpa using pow_le_pow_of_le_one hx h (show 1 ≤ e from he)
      exact hpow.trans (mul_le_mul (mul_le_mul_of_nonneg_right hk hm'.le)
        hxp (by positivity) (by positivity))
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hM) h
  refine (hlin.trans (mul_le_mul_of_nonneg_left hx' (by positivity))).trans_eq ?_
  unfold loss
  ring

/-- The selected vector belongs to a unimodular basis. In particular it is primitive. -/
theorem short_vector {D e : ℕ} {K M : ℝ} {φ : Idx e → ℤ}
    (hK : 0 < K) (hM : 1 ≤ M) (he : 0 < e) (heD : e ≤ D)
    (hdeg : (toPoly (fun i => (φ i : ℚ))).totalDegree = e)
    (hbound : ∀ r s : ℤ, |(leadingValue φ r s : ℝ)| ≤
      (dim e : ℝ) * K * M * T.size r s ^ e) :
    ∃ r s : ℤ, (∃ u v : ℤ, |r*v-s*u| = 1) ∧
      |(r : ℝ)| ≤ 2 * loss D K * M * (T.P + |T.γ| * T.q) ∧
      |(s : ℝ) - (r : ℝ) * T.σ| ≤ 2 * loss D K * M * T.q := by
  obtain ⟨r,s,u,v,hunit,hm,hprod⟩ := T.planar_basis_unit
  have hd : r*v-s*u ≠ 0 := by intro h; simp [h] at hunit
  have hsecond := T.second_size_bound hK hM he heD hdeg hbound hd hm
  have hl := loss_pos (he.trans_le heD) hK
  have hM' := zero_lt_one.trans_le hM
  have hshort : T.size r s ≤ 2 * loss D K * M * (T.q*T.P) := by
    calc
      _ ≤ T.size r s * (loss D K * M * T.size u v) :=
        le_mul_of_one_le_right (T.size_nonneg _ _) hsecond
      _ = loss D K * M * (T.size r s * T.size u v) := by ring
      _ ≤ loss D K * M * (2 * (T.q*T.P)) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  obtain ⟨hr,hs⟩ := T.size_bounds hshort
  refine ⟨r,s,⟨u,v,hunit⟩,hr.trans_eq ?_,hs.trans_eq ?_⟩
  · have hq := T.q_pos
    have hp := T.P_pos
    field_simp
  · rw [← mul_assoc, mul_div_cancel_right₀ _ T.P_pos.ne']

end Tube

end ConvexGraph.Packing
