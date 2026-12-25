import ConvexGraph.Basic

/-!
# §§1.1, 7 · 由归一化的计数估计恢复一般常数

以正整数 b ≥ B 作纵向伸缩。各阶区间内导数及三阶导数的总变差
均受相同的因子 1/b 控制。横坐标则用单射 x ↦ b*x。
-/

open Set
open scoped ENNReal NNReal

namespace ConvexGraph

/-- 端点仍取区间内导数。 -/
theorem jet_div_const (r : ℕ) (f : ℝ → ℝ) (b : ℝ) :
    jet r (fun x => f x / b) = fun x => jet r f x / b := by
  unfold jet
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDerivWithin_succ, ih, iteratedDerivWithin_succ]
    funext x
    exact derivWithin_div_const _ _

theorem variation_div_const_le (g : ℝ → ℝ) {b : ℝ} (hb : 0 < b) :
    eVariationOn (fun x => g x / b) unitSeg ≤
      ENNReal.ofReal b⁻¹ * eVariationOn g unitSeg := by
  let L : ℝ≥0 := ⟨b⁻¹, by positivity⟩
  have hL : LipschitzOnWith L (fun x : ℝ => x / b) univ := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x _ y _
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hb, div_eq_mul_inv, mul_comm]
    exact le_rfl
  have hv := hL.comp_eVariationOn_le (g := g) (s := unitSeg) (fun _ _ => mem_univ _)
  rw [ENNReal.coe_nnreal_eq] at hv
  exact hv

/-- Scaling all the interval derivatives by the same positive constant. -/
theorem Regular.div_const {B b : ℝ} {k : ℕ} {f : ℝ → ℝ} (hf : Regular k B f)
    (hb : 0 < b) (hBb : B ≤ b) : Regular k 1 (fun t => f t / b) := by
  obtain ⟨hc,hd,hj⟩ := hf
  refine ⟨⟨hc.1, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy a c ha hc' hac
    have h := div_lt_div_of_pos_right (hc.2 hx hy hxy ha hc' hac) hb
    simpa only [smul_eq_mul, add_div, mul_div_assoc] using h
  · simpa only [div_eq_mul_inv, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] using
      (contDiffOn_const (c := (ContinuousLinearMap.id ℝ ℝ).smulRight b⁻¹)).clm_apply hd
  · intro r hr t ht
    rw [jet_div_const, abs_div, abs_of_pos hb, div_le_one hb]
    exact (hj r hr t ht).trans hBb

/-- 允许用任意不小于 B 的正实数归一化两个分析条件。 -/
theorem BVSeparate.div_const {B b : ℝ} {f : ℝ → ℝ} (hf : BVSeparate B f)
    (hb : 0 < b) (hBb : B ≤ b) : BVSeparate 1 (fun t => f t / b) := by
  obtain ⟨hr, hv⟩ := hf
  refine ⟨hr.div_const hb hBb, ?_⟩
  · rw [jet_div_const]
    refine (variation_div_const_le _ hb).trans ((mul_le_mul_right hv _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by rw [← div_eq_inv_mul, div_le_one hb]; exact hBb)

theorem bvCore_of_normalized
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → ℝ, BVSeparate 1 f →
      ∀ N : ℝ, 2 ≤ N → (count f N : ℝ) ≤ K * N ^ (1 / 2 + ε)) : BVCore := by
  intro B hB ε hε
  obtain ⟨b, hb⟩ := exists_nat_gt B
  have hb₁ := hB.trans hb.le
  have hb₀ := zero_lt_one.trans_le hb₁
  have hbn : 0 < b := by exact_mod_cast hb₀
  obtain ⟨K, hK, hbound⟩ := h ε hε
  refine ⟨K * (b : ℝ) ^ (1 / 2 + ε), by positivity, ?_⟩
  intro f hf N hN
  have hn : 0 < N := by linarith
  have hbn' := hN.trans (le_mul_of_one_le_left hn.le hb₁)
  refine (Nat.cast_le.mpr (count_rescale f hn b hbn)).trans
    ((hbound _ (hf.div_const hb₀ hb.le) _ hbn').trans_eq ?_)
  rw [Real.mul_rpow hb₀.le hn.le, mul_assoc]

end ConvexGraph
