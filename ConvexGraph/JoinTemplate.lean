import ConvexGraph.SmoothAbs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# §8.2 · 正曲率的接头模板

用 (P+Q+χ(P-Q))/2 在原点附近光滑连接两条抛物线。
统一取 ε = 1/1920，在 |x| ≥ 1/64 处恢复指定的原始弧。
-/

namespace ConvexGraph.Endpoint

open Set Filter
open scoped ContDiff Topology

private def Curved (F : ℝ → ℝ) (x : ℝ) : Prop :=
  ContDiffAt ℝ ∞ F x ∧ 0 < deriv (deriv F) x

private theorem Curved.congr {F G : ℝ → ℝ} {x : ℝ}
    (h : Curved F x) (he : G =ᶠ[𝓝 x] F) : Curved G x :=
  ⟨h.1.congr_of_eventuallyEq he, by rw [he.deriv.deriv_eq]; exact h.2⟩

private noncomputable def blend (P Q χ : ℝ → ℝ) (t : ℝ) :=
  (P t + Q t + χ (P t - Q t)) / 2

private theorem blend_pos {a b c d u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| ≤ 1) (hd : 0 ≤ d) :
    0 < (a + b + (d * u * u + c * (a - b))) / 2 := by
  have hh := mul_nonneg hd (sq_nonneg u)
  obtain ⟨hl,hr⟩ := abs_le.mp hc
  rcases le_total a b with h | h
  · linarith only [ha, hh, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]
  · linarith only [hb, hh, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]

private theorem blend_curved {P Q χ : ℝ → ℝ} {x : ℝ}
    (hP : ∀ᶠ t in 𝓝 x, Curved P t) (hQ : ∀ᶠ t in 𝓝 x, Curved Q t)
    (hχ : ContDiff ℝ ∞ χ) (h₁ : ∀ t, |deriv χ t| ≤ 1) (h₂ : ∀ t, 0 ≤ deriv (deriv χ) t) :
    Curved (blend P Q χ) x := by
  obtain ⟨hp, hp'⟩ := hP.self_of_nhds
  obtain ⟨hq, hq'⟩ := hQ.self_of_nhds
  refine ⟨((hp.add hq).add (hχ.contDiffAt.comp x (hp.sub hq))).div_const 2, ?_⟩
  have hχd := hχ.differentiable (by simp)
  have he : deriv (blend P Q χ) =ᶠ[𝓝 x] fun y =>
      (deriv P y + deriv Q y + deriv χ (P y - Q y) * (deriv P y - deriv Q y)) / 2 := by
    filter_upwards [hP, hQ] with y hy hz
    have hp₁ := (hy.1.differentiableAt (by simp)).hasDerivAt
    have hq₁ := (hz.1.differentiableAt (by simp)).hasDerivAt
    have hc := (hχd (P y - Q y)).hasDerivAt.comp y (hp₁.sub hq₁)
    exact (((hp₁.add hq₁).add hc).div_const 2).deriv
  have hp₁ := (hp.differentiableAt (by simp)).hasDerivAt
  have hq₁ := (hq.differentiableAt (by simp)).hasDerivAt
  have hp₂ := (differentiableAt_of_deriv_ne_zero hp'.ne').hasDerivAt
  have hq₂ := (differentiableAt_of_deriv_ne_zero hq'.ne').hasDerivAt
  have hχd' := (contDiff_infty_iff_deriv.mp hχ).2.differentiable (by simp)
  have hc := (hχd' (P x - Q x)).hasDerivAt.comp x (hp₁.sub hq₁)
  have hd := ((hp₂.add hq₂).add (hc.mul (hp₂.sub hq₂))).div_const 2
  rw [he.deriv_eq]
  exact hd.deriv.symm ▸ blend_pos (u := deriv P x - deriv Q x) hp' hq'
    (h₁ (P x - Q x)) (h₂ (P x - Q x))

private theorem sqrt_curved {a c d x : ℝ} (hd : 0 < d) (hx : 0 < a + x) :
    Curved (fun t => (c - Real.sqrt (a + t)) / d) x := by
  have hs : ContDiffAt ℝ ∞ (fun t => Real.sqrt (a + t)) x :=
    (contDiffAt_const.add contDiffAt_id).sqrt hx.ne'
  refine ⟨(contDiffAt_const.sub hs).div_const d, ?_⟩
  have he : deriv (fun t => (c - Real.sqrt (a + t)) / d) =ᶠ[𝓝 x]
      fun t => -((2 * Real.sqrt (a + t))⁻¹) / d := by
    filter_upwards [lt_mem_nhds (show -a < x by linarith)] with y hy
    have hy' : 0 < a + y := by linarith
    have hr := ((hasDerivAt_id' y).const_add a).sqrt hy'.ne'
    simpa only [one_div] using ((hr.const_sub c).div_const d).deriv
  have ht := ((hasDerivAt_id' x).const_add a).sqrt hx.ne'
  have h₀ : 0 < 2 * Real.sqrt (a + x) := by positivity
  have hsecond := (((ht.const_mul 2).inv h₀.ne').neg.div_const d).deriv
  rw [he.deriv_eq]
  simp only [Pi.neg_apply, Pi.inv_apply, neg_div, neg_neg] at hsecond ⊢
  rw [hsecond]
  positivity

private noncomputable def leftArc (x : ℝ) := 2 - Real.sqrt (4 + x)
private noncomputable def rightArc (θ x : ℝ) := (θ - Real.sqrt (θ ^ 2 + x)) / 16

private theorem left_curved {x : ℝ} (hx : -7/2 < x) : Curved leftArc x := by
  simpa only [div_one] using!
    (sqrt_curved (c := 2) zero_lt_one (show 0 < 4 + x by linarith))

private theorem right_curved {x θ : ℝ} (hθ : 1/4 ≤ θ) (hx : -1/32 < x) :
    Curved (rightArc θ) x :=
  sqrt_curved (by norm_num) (by nlinarith)

/-- 将两根式有理化。左侧分母至多为 5，右侧分母至少为 6。 -/
private theorem arc_separation {x θ : ℝ} (hθ : 1/4 ≤ θ) (hx : -1/32 < x) (hx' : x < 1/32) :
    ∃ k : ℝ, 1/30 ≤ k ∧ leftArc x - rightArc θ x = -x * k := by
  let a := Real.sqrt (4 + x)
  let b := Real.sqrt (θ^2 + x)
  have ha : a^2 = 4 + x := Real.sq_sqrt (by linarith)
  have hb : b^2 = θ^2 + x := Real.sq_sqrt (by nlinarith)
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
  have ha' : 2 + a ≤ 5 := by nlinarith
  have hb' : 6 ≤ 16 * (θ + b) := by
    have : 1/8 ≤ b := by nlinarith
    linarith
  have haP : 0 < 2 + a := by linarith
  have hbP : 0 < θ + b := by linarith
  refine ⟨1/(2+a) - 1/(16 * (θ+b)), ?_, ?_⟩
  · have hl : 1 / 5 ≤ 1 / (2 + a) := one_div_le_one_div_of_le haP ha'
    have hr : 1 / (16 * (θ + b)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hb'
    linarith only [hl,hr]
  · have hl : leftArc x = -x * (1 / (2 + a)) := by
      change 2 - a = _
      rw [← mul_div_assoc, mul_one, eq_div_iff haP.ne']
      linarith only [ha]
    have hr : rightArc θ x = -x * (1 / (16 * (θ + b))) := by
      change (θ - b) / 16 = _
      rw [← mul_div_assoc, mul_one, eq_div_iff (by positivity)]
      field_simp
      linarith only [hb]
    rw [hl, hr, mul_sub]

private noncomputable def stitch (θ : ℝ) (χ : ℝ → ℝ) (x : ℝ) :=
  if x ≤ -(1/64 : ℝ) then leftArc x else
  if 1/64 ≤ x then rightArc θ x else blend leftArc (rightArc θ) χ x

private theorem stitch_eq_blend {θ x : ℝ} {χ : ℝ → ℝ} (hθ : 1/4 ≤ θ)
    (hχ : ∀ t, 1/1920 ≤ |t| → χ t = |t|) (hx : -1/32 < x) (hx' : x < 1/32) :
    stitch θ χ x = blend leftArc (rightArc θ) χ x := by
  obtain ⟨k, hk, he⟩ := arc_separation hθ hx hx'
  unfold stitch
  split_ifs with hl hr
  · have hd : 1/1920 ≤ leftArc x - rightArc θ x := by
      rw [he]
      nlinarith
    have hd' := show 0 ≤ leftArc x - rightArc θ x by linarith
    unfold blend
    rw [hχ _ ((abs_of_nonneg hd').symm ▸ hd), abs_of_nonneg hd']
    ring
  · have hd : leftArc x - rightArc θ x ≤ -(1/1920) := by
      rw [he]
      nlinarith
    have hd' := show leftArc x - rightArc θ x ≤ 0 by linarith
    unfold blend
    rw [hχ _ (by rw [abs_of_nonpos hd']; linarith), abs_of_nonpos hd']
    ring
  · rfl

/-- 单一接头模板。开区间上的普通导数用于后续的平移和缩放。
θ 的范围取自论文，分母估计只需下界。 -/
theorem exists_template {θ : ℝ} (hθ : 1/4 ≤ θ) (_hθ' : θ ≤ 1) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ ∞ F (Set.Ioi (-7/2)) ∧
      (∀ x > (-7/2 : ℝ), 0 < deriv (deriv F) x) ∧
      (∀ x > (-7/2 : ℝ), x ≤ -(1/64 : ℝ) → F x = 2 - Real.sqrt (4+x)) ∧
      (∀ x ≥ (1/64 : ℝ), F x = (θ-Real.sqrt (θ^2+x))/16) := by
  obtain ⟨χ,hχ,he,h₁,h₂⟩ := exists_smooth_abs (show (0 : ℝ) < 1 / 1920 by norm_num)
  have hc (x : ℝ) (hx : -7/2 < x) : Curved (stitch θ χ) x := by
    by_cases hl : x < -(1/64 : ℝ)
    · apply (left_curved hx).congr
      filter_upwards [gt_mem_nhds hl] with y hy
      exact if_pos hy.le
    by_cases hr : 1/64 < x
    · apply (right_curved hθ (show -1/32 < x by linarith)).congr
      filter_upwards [lt_mem_nhds hr] with y hy
      unfold stitch
      rw [if_neg (by linarith : ¬ y ≤ -(1/64 : ℝ)), if_pos hy.le]
    have ha : -1/32 < x := by linarith
    have hb : x < 1/32 := by linarith
    have hp : ∀ᶠ t in 𝓝 x, Curved leftArc t := by
      filter_upwards [lt_mem_nhds hx] with y hy using left_curved hy
    have hq : ∀ᶠ t in 𝓝 x, Curved (rightArc θ) t := by
      filter_upwards [lt_mem_nhds ha] with y hy using right_curved hθ hy
    apply (blend_curved hp hq hχ h₁ h₂).congr
    filter_upwards [lt_mem_nhds ha, gt_mem_nhds hb] with y hy hy'
    exact stitch_eq_blend hθ he hy hy'
  refine ⟨stitch θ χ, fun x hx => (hc x hx).1.contDiffWithinAt, fun x hx => (hc x hx).2,
    fun _ _ h => if_pos h, ?_⟩
  intro x hx
  unfold stitch
  rw [if_neg (by linarith : ¬ x ≤ -(1/64 : ℝ)), if_pos hx]
  rfl

end ConvexGraph.Endpoint
