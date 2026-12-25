import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# §8.2 · 光滑凸函数替换绝对值

令 g 从 0 光滑单调过渡到 1，过渡区间为 [0, ε]，取 A 为在 0 处消失的原函数。
将 A(t) + A(-t) 平移常数 ε - A(ε)，便在两侧精确恢复绝对值。
-/

namespace ConvexGraph.Endpoint

open Set
open scoped ContDiff

theorem exists_smooth_abs {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, ε ≤ |t| → χ t = |t|) ∧
      (∀ t, |deriv χ t| ≤ 1) ∧ ∀ t, 0 ≤ deriv (deriv χ) t := by
  let g := fun t : ℝ => Real.smoothTransition (t / ε)
  have hg : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)
  have hm : Monotone g := fun _ _ h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right h hε.le)
  have h0 (t : ℝ) : 0 ≤ g t := Real.smoothTransition.nonneg _
  have h1 (t : ℝ) : g t ≤ 1 := Real.smoothTransition.le_one _
  let A := fun t : ℝ => ∫ s in (0 : ℝ)..t, g s
  have hd (t : ℝ) : HasDerivAt A (g t) t :=
    (hg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hA : ContDiff ℝ ∞ A := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩
    rwa [show deriv A = g from funext fun t => (hd t).deriv]
  have hneg (t : ℝ) (ht : t ≤ 0) : A t = 0 := by
    have he : EqOn g (fun _ => 0) (uIcc 0 t) := by
      rw [uIcc_of_ge ht]
      exact fun _ hs => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hs.2 hε.le)
    unfold A
    rw [intervalIntegral.integral_congr he]
    simp
  have hpos (t : ℝ) (ht : ε ≤ t) : A t = A ε + (t - ε) := by
    have he : EqOn g (fun _ => 1) (uIcc ε t) := by
      rw [uIcc_of_le ht]
      exact fun _ hs => Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr hs.1)
    unfold A
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable 0 ε) (hg.continuous.intervalIntegrable ε t),
      intervalIntegral.integral_congr he]
    simp
  let χ := fun t => A t + A (-t) + (ε - A ε)
  have hχ : deriv χ = fun t => g t - g (-t) := by
    funext t
    have h := ((hd t).add ((hd (-t)).comp t (hasDerivAt_id' t).neg)).add_const (ε - A ε)
    simpa only [χ, Function.comp_def, Pi.add_apply, mul_neg_one, sub_eq_add_neg] using h.deriv
  refine ⟨χ, (hA.add (hA.comp contDiff_id.neg)).add contDiff_const, ?_, ?_, ?_⟩
  · intro t ht
    unfold χ
    rcases le_abs.mp ht with h | h
    · rw [hpos t h, hneg (-t) (by linarith), abs_of_nonneg (hε.le.trans h)]
      ring
    · rw [hpos (-t) h, hneg t (by linarith), abs_of_nonpos (by linarith)]
      ring
  · intro t
    rw [hχ]
    exact abs_le.mpr ⟨by linarith only [h0 t, h1 (-t)], by linarith only [h1 t, h0 (-t)]⟩
  · have hm' : Monotone (deriv χ) := by
      rw [hχ]
      exact fun _ _ h => sub_le_sub (hm h) (hm (neg_le_neg h))
    exact fun _ => hm'.deriv_nonneg

end ConvexGraph.Endpoint
