import ConvexGraph.ArcChart

/-!
# §8.2 · 接头模板的重叠区及预留中段

将两侧都还原到以第 i 条抛物线左端点为原点的坐标。
重叠区内两个模板给出同一条抛物线，且每条弧的中段保留精确的参数公式。
-/

namespace ConvexGraph.Endpoint

private noncomputable def parabola (i : ℕ) (t : ℝ) :=
  Y i + a i * (width i - Real.sqrt (width i ^ 2 + (t - X i)))

private theorem chart_left {i : ℕ} {t : ℝ} (ht : t ∈ cell i)
    (hc : coord i t ≤ -(1/64 : ℝ)) : chart i t = parabola i t := by
  have hw := width_pos i
  have he : 4 + coord i t = (width i ^ 2 + (t - X i)) / width i ^ 2 := by
    rw [coord, X_step]
    field_simp
    ring
  rw [chart, (model_spec i).2.2.1 _ (coord_gt ht) hc, he,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hw.le, Y_step, parabola]
  field_simp
  ring

private theorem chart_right {i : ℕ} {t : ℝ} (hc : 1/64 ≤ coord i t) :
    chart i t = parabola (i+1) t := by
  have hw := width_pos i
  have he : ratio i ^ 2 + coord i t =
      (width (i+1) ^ 2 + (t - X (i+1))) / width i ^ 2 := by
    rw [ratio, coord, div_pow, add_div]
  rw [chart, (model_spec i).2.2.2 _ hc, he, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq hw.le, parabola, a_step, ratio]
  field_simp

/-- 在交集内，第 i 个模板的右支与第 i+1 个模板的左支完全相同。 -/
theorem chart_match (i : ℕ) {t : ℝ} (ht : t ∈ cell i) (ht' : t ∈ cell (i+1)) :
    chart i t = chart (i+1) t := by
  have hw := width_pos i
  have hw' := width_pos (i+1)
  have hlo := ht'.1
  have hhi := ht.2
  rw [lower] at hlo
  rw [upper] at hhi
  have hratio : (width i / 4) ^ 2 ≤ width (i+1) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    rcases width_step i with h | h | h <;> linarith
  have hright : 1/64 ≤ coord i t := by
    rw [coord, le_div_iff₀ (by positivity)]
    linarith only [hlo, hratio, sq_nonneg (width i)]
  have hleft : coord (i+1) t ≤ -(1/64 : ℝ) := by
    rw [coord, X_step (i+1), div_le_iff₀ (by positivity)]
    linarith only [hhi, sq_nonneg (width (i+1))]
  exact (chart_right hright).trans (chart_left ht' hleft).symm

/-- 预留参数区间 [u/4,3u/4] 的水平位移介于 u²/2 与 33u²/16 之间。 -/
theorem chart_middle (i : ℕ) (s : ℝ) (hl : width i / 4 ≤ s)
    (hu : s ≤ 3 * width i / 4) :
    let z := X i + arcX (width i) s
    z ∈ cell i ∧ chart i z = Y i - a i * s := by
  intro z
  have hw := width_pos i
  have hw₂ := pow_pos hw 2
  have hs : 0 < s := by linarith
  have hlo : width i ^ 2 / 2 ≤ arcX (width i) s := by
    unfold arcX
    linarith only [mul_le_mul_of_nonneg_right hl hw.le, sq_nonneg s]
  have hhi : arcX (width i) s ≤ 33 * width i ^ 2 / 16 := by
    unfold arcX
    linarith only [mul_le_mul hu (add_le_add (le_refl (2 * width i)) hu)
      (by positivity) (by positivity)]
  have hz : z ∈ cell i := by
    unfold z
    constructor
    · linarith only [lower_le i, hlo, hw₂]
    · rw [upper, X_step i]
      linarith only [hhi, hw₂, sq_nonneg (width (i+1))]
  have hc : coord i z ≤ -(1/64 : ℝ) := by
    unfold z
    rw [coord, X_step, div_le_iff₀ hw₂]
    linarith only [hhi, hw₂]
  have he : width i ^ 2 + (z - X i) = (width i + s) ^ 2 := by
    unfold z arcX
    ring
  refine ⟨hz, ?_⟩
  rw [chart_left hz hc, parabola, he, Real.sqrt_sq (by positivity)]
  ring

end ConvexGraph.Endpoint
