import ConvexGraph.Basic
import Mathlib.Analysis.Calculus.Taylor

/-!
# §§3.1, 7 · 三阶余项

在每个小区间上使用二阶 Taylor 多项式的 Lagrange 余项。
中间点处的三阶导数与左端点处的差，可由局部变差或 Lipschitz 条件控制。
所有 jet 均相对于原始闭区间 [0,1] 定义。
-/

namespace ConvexGraph

open Set

variable {f : ℝ → ℝ} {a b N X₀ X H : ℝ}

private theorem subinterval_jet (hf : ContDiffOn ℝ 3 f unitSeg) (hab : a < b)
    (hs : Icc a b ⊆ unitSeg) {r : ℕ} (hr : r ≤ 3) {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin r f (Icc a b) x = jet r f x := by
  have hd : ContDiffOn ℝ (r : ℕ) f unitSeg := hf.of_le (by exact_mod_cast hr)
  unfold jet
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hs (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc zero_lt_one) hd hx]

/-- 左端点可以等于右端点。 -/
theorem cubic_mean_value (hf : ContDiffOn ℝ 3 f unitSeg) (ha : a ∈ unitSeg)
    (hb : b ∈ unitSeg) (hab : a ≤ b) :
    ∃ c ∈ Icc a b, f b - f a - jet 1 f a * (b - a) =
      jet 2 f a * (b - a) ^ 2 / 2 + jet 3 f c * (b - a) ^ 3 / 6 := by
  rcases hab.eq_or_lt with rfl | h
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  have hs : Icc a b ⊆ unitSeg := Icc_subset_Icc ha.1 hb.2
  have ht := hf.mono hs
  have hd : ContDiffOn ℝ (2 : ℕ) f (uIcc a b) := by
    rw [uIcc_of_le h.le]
    exact ht.of_le (by norm_num)
  have he : DifferentiableOn ℝ (iteratedDerivWithin 2 f (uIcc a b)) (uIoo a b) := by
    apply DifferentiableOn.mono _ uIoo_subset_uIcc_self
    rw [uIcc_of_le h.le]
    exact ht.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc h)
  obtain ⟨c, hc, heq⟩ := taylor_mean_remainder_lagrange h.ne hd he
  have hc' := uIoo_subset_uIcc_self hc
  rw [uIcc_of_le h.le] at hc' heq
  rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval,
    subinterval_jet hf h hs (r := 1) (by decide) (left_mem_Icc.mpr h.le),
    subinterval_jet hf h hs (r := 2) (by decide) (left_mem_Icc.mpr h.le),
    subinterval_jet hf h hs (r := 3) (by decide) hc'] at heq
  refine ⟨c, hc', ?_⟩
  norm_num [smul_eq_mul, Nat.factorial] at heq ⊢
  linarith only [heq]

/-- 物理坐标中的三阶系数。保留中间导数 d，方便后续切变时一并控制
三阶项本身与三阶项系数变化造成的误差。 -/
theorem physical_cubic (hf : Regular 3 1 f) (hN : 0 < N)
    (ha : X₀ / N ∈ unitSeg) (hb : X / N ∈ unitSeg) (hX : X₀ ≤ X)
    (hω : ∀ t ∈ Icc (X₀ / N) (X / N), |jet 3 f t - jet 3 f (X₀ / N)| ≤ H / N) :
    ∃ d : ℝ, |d| ≤ 1 ∧ |d - jet 3 f (X₀ / N)| ≤ H / N ∧
      N * f (X / N) - N * f (X₀ / N) - jet 1 f (X₀ / N) * (X - X₀) =
      jet 2 f (X₀ / N) / (2 * N) * (X - X₀) ^ 2 + d / (6 * N ^ 2) * (X - X₀) ^ 3 := by
  obtain ⟨c, hc, he⟩ := cubic_mean_value hf.2.1 ha hb (div_le_div_of_nonneg_right hX hN.le)
  refine ⟨jet 3 f c, hf.2.2 3 le_rfl c (Icc_subset_Icc ha.1 hb.2 hc), hω c hc, ?_⟩
  rw [← sub_div] at he
  calc
    _ = N * (f (X / N) - f (X₀ / N) - jet 1 f (X₀ / N) * ((X - X₀) / N)) := by
      field_simp
    _ = _ := by rw [he]; field_simp

/-- 统一的余项界。BV 情形取 H 为短组跨度上界。 -/
theorem cubic_taylor (hf : Regular 3 1 f) (hN : 0 < N)
    (ha : X₀ / N ∈ unitSeg) (hb : X / N ∈ unitSeg) (hX : X₀ ≤ X)
    (hω : ∀ t ∈ Icc (X₀ / N) (X / N), |jet 3 f t - jet 3 f (X₀ / N)| ≤ H / N) :
    |N * f (X / N) - N * f (X₀ / N) - jet 1 f (X₀ / N) * (X - X₀) -
      jet 2 f (X₀ / N) / (2 * N) * (X - X₀) ^ 2 -
      jet 3 f (X₀ / N) / (6 * N ^ 2) * (X - X₀) ^ 3| ≤
      H * (X - X₀) ^ 3 / (6 * N ^ 3) := by
  obtain ⟨d, _, hd, he⟩ := physical_cubic hf hN ha hb hX hω
  have hx := sub_nonneg.mpr hX
  rw [he, add_sub_cancel_left, ← sub_mul, ← sub_div, abs_mul, abs_div,
    abs_of_pos (by positivity : 0 < 6 * N ^ 2), abs_of_nonneg (by positivity : 0 ≤ (X - X₀)^3)]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (by positivity))
    (by positivity : 0 ≤ (X-X₀)^3)).trans_eq ?_
  field_simp

/-- Lipschitz 情形直接取 H = X-X₀，给出四阶余项。 -/
theorem cubic_taylor_lip (hf : LipHyp 1 f) (hN : 0 < N)
    (ha : X₀ / N ∈ unitSeg) (hb : X / N ∈ unitSeg) (hX : X₀ ≤ X) :
    |N * f (X / N) - N * f (X₀ / N) - jet 1 f (X₀ / N) * (X - X₀) -
      jet 2 f (X₀ / N) / (2 * N) * (X - X₀) ^ 2 -
      jet 3 f (X₀ / N) / (6 * N ^ 2) * (X - X₀) ^ 3| ≤
      (X - X₀) ^ 4 / (6 * N ^ 3) := by
  rw [show (X - X₀)^4 = (X - X₀) * (X - X₀)^3 by ring]
  apply cubic_taylor hf.1 hN ha hb hX
  intro t ht
  refine (hf.2 t (Icc_subset_Icc ha.1 hb.2 ht) _ ha).trans ?_
  rw [one_mul, abs_of_nonneg (sub_nonneg.mpr ht.1), sub_div]
  exact sub_le_sub ht.2 le_rfl

end ConvexGraph
