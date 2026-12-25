import ConvexGraph.Counting
import ConvexGraph.Triangle
import Mathlib.Analysis.Convex.Deriv

/-!
# §6. Slopes at starting points on the normalized graph

The starting parameters are in [0,1]. For a fixed horizontal span range with
lower endpoint H₀, one can take d = H₀/N by disjointness. Only the curvature at
the starting point is used, and it may vanish elsewhere on the curve.
-/

noncomputable section
namespace ConvexGraph.Counting

variable {ι : Type*} {f : ℝ → ℝ} {a b d X ρ : ℝ}

/-- The tangent slope increases on the closed interval, including both endpoints. -/
theorem mono_slope (hf : Regular 3 1 f) : MonotoneOn (jet 1 f) unitSeg := by
  rw [jet, iteratedDerivWithin_one]
  exact (hf.1.strictMonoOn_derivWithin (hf.2.1.differentiableOn (by norm_num))).monotoneOn

/-- Two-sided bounds from the value of the second derivative at the left endpoint. -/
theorem slope_increment (hf : Regular 3 1 f) (ha : a ∈ unitSeg) (hb : b ∈ unitSeg)
    (hab : a ≤ b) :
    (jet 2 f a - (b - a)) * (b - a) ≤ jet 1 f b - jet 1 f a ∧
    jet 1 f b - jet 1 f a ≤ (jet 2 f a + (b - a)) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨c, hc, hder⟩ := jet_mean_value (n := 1) hf.2.1 (by decide) ha hb hab
  have hc' : c ∈ unitSeg := ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
  have hdiff := jet_two_lipschitz hf le_rfl ha hc'
  rw [one_mul, abs_of_pos (sub_pos.mpr hc.1)] at hdiff
  obtain ⟨h₁, h₂⟩ := abs_le.mp hdiff
  have hba := sub_pos.mpr hab
  rw [← (eq_div_iff hba.ne').mp hder]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [hc.2]) hba.le,
    mul_le_mul_of_nonneg_right (by linarith [hc.2]) hba.le⟩

/-- The gap estimate uses only the first d units of parameter length. -/
theorem slope_gap_of_le (hf : Regular 3 1 f) (ha : a ∈ unitSeg) (hb : b ∈ unitSeg)
    (hd : 0 < d) (hdρ : d ≤ ρ / 2) (hk : ρ ≤ jet 2 f a) (hab : d ≤ b - a) :
    ρ * d / 2 ≤ jet 1 f b - jet 1 f a := by
  have had : a + d ≤ b := by linarith
  have hc : a + d ∈ unitSeg := ⟨by linarith [ha.1], had.trans hb.2⟩
  have hinc := (slope_increment hf ha hc (by linarith)).1
  rw [add_sub_cancel_left] at hinc
  have hh : ρ / 2 * d ≤ (jet 2 f a - d) * d :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  linarith [mono_slope hf hc hb had]

theorem slope_gap (hf : Regular 3 1 f) (ha : a ∈ unitSeg) (hb : b ∈ unitSeg)
    (hd : 0 < d) (hdρ : d ≤ ρ / 2) (hka : ρ ≤ jet 2 f a) (hkb : ρ ≤ jet 2 f b)
    (hab : d ≤ |a - b|) :
    ρ * d / 2 ≤ |jet 1 f a - jet 1 f b| := by
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hab
    rw [abs_sub_comm]
    exact (slope_gap_of_le hf ha hb hd hdρ hka hab).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hab
    exact (slope_gap_of_le hf hb ha hd hdρ hkb hab).trans (le_abs_self _)

theorem slope_oscillation_of_le (hf : Regular 3 1 f) (ha : a ∈ unitSeg) (hb : b ∈ unitSeg)
    (hX : 0 < X) (hρ : 0 ≤ ρ) (hk : jet 2 f a ≤ 2 * ρ) (hab : a ≤ b)
    (hlen : b - a ≤ 1 / X) :
    jet 1 f b - jet 1 f a ≤ 2 * ρ / X + 1 / X ^ 2 := by
  calc
    _ ≤ (jet 2 f a + (b - a)) * (b - a) := (slope_increment hf ha hb hab).2
    _ ≤ (2 * ρ + 1 / X) * (1 / X) :=
      mul_le_mul (add_le_add hk hlen) hlen (sub_nonneg.mpr hab) (by positivity)
    _ = _ := by ring

theorem slope_oscillation (hf : Regular 3 1 f) (ha : a ∈ unitSeg) (hb : b ∈ unitSeg)
    (hX : 0 < X) (hρ : 0 ≤ ρ) (hka : jet 2 f a ≤ 2 * ρ) (hkb : jet 2 f b ≤ 2 * ρ)
    (hab : |a - b| ≤ 1 / X) :
    |jet 1 f a - jet 1 f b| ≤ 2 * ρ / X + 1 / X ^ 2 := by
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (mono_slope hf ha hb h))]
    exact slope_oscillation_of_le hf ha hb hX hρ hka h (abs_sub_le_iff.mp hab).2
  · rw [abs_of_nonneg (sub_nonneg.mpr (mono_slope hf hb ha h))]
    exact slope_oscillation_of_le hf hb ha hX hρ hkb h (abs_sub_le_iff.mp hab).1

/-- §6 and §9 on the normalized graph. The parameters d and X correspond
respectively to H₀/N and R₀. No lower bound on curvature between groups is required. -/
theorem count_curve_groups (S : Finset ι) (t : ι → ℝ) (r s : ι → ℤ)
    {A R : ℝ} (hf : Regular 3 1 f)
    (hd : 0 < d) (hdρ : d ≤ ρ / 2) (hA : 0 ≤ A) (hX : 1 ≤ X) (hXR : X ≤ R)
    (hAR : A * R ≤ 1) (ht : ∀ i ∈ S, t i ∈ unitSeg)
    (curv : ∀ i ∈ S, ρ ≤ jet 2 f (t i) ∧ jet 2 f (t i) ≤ 2 * ρ)
    (spacing : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ |t i - t j|)
    (denom : ∀ i ∈ S, X ≤ (r i : ℝ) ∧ (r i : ℝ) ≤ 2 * X)
    (direction : ∀ i ∈ S, |(s i : ℝ) - (r i : ℝ) * jet 1 f (t i)| ≤ A) :
    (S.card : ℝ) ≤ 52 * (1 + ρ * R) * (R + A / (ρ * d / 2)) := by
  have hρ : 0 < ρ := by linarith
  apply count_groups_at_scale S t (fun i => jet 1 f (t i)) r s hρ.le hA hX hXR
    (by positivity) hAR ht denom direction
  · intro i hi j hj hne
    exact slope_gap hf (ht i hi) (ht j hj) hd hdρ (curv i hi).1 (curv j hj).1
      (spacing i hi j hj hne)
  · intro i hi j hj
    exact slope_oscillation hf (ht i hi) (ht j hj) (zero_lt_one.trans_le hX) hρ.le
      (curv i hi).2 (curv j hj).2

end ConvexGraph.Counting
