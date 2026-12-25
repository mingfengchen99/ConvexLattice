import ConvexGraph.Basic

/-!
# §1. 论文中的导数上确界与总变差条件

在扩展非负实数中取上确界，使定义也适用于无界函数。
由和式上界推出上确界有限后，取其实数值作为 `BVHyp` 中的见证。
-/

noncomputable section

open scoped ENNReal

namespace ConvexGraph

/-- 0 至 k 阶区间内导数的绝对值在整个闭区间上的共同上确界。 -/
def maxJet (k : ℕ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ r : Fin (k+1), ⨆ t : ↥unitSeg, ENNReal.ofReal |jet r.val f t.val|

theorem regular_iff_maxJet {B : ℝ} (hB : 0 ≤ B) {k : ℕ} {f : ℝ → ℝ} :
    Regular k B f ↔ StrictConvexOn ℝ unitSeg f ∧ ContDiffOn ℝ k f unitSeg ∧
      maxJet k f ≤ ENNReal.ofReal B := by
  simp only [Regular, maxJet, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hB]
  constructor
  · rintro ⟨hc, hd, h⟩
    exact ⟨hc, hd, fun r t => h r.val (Nat.le_of_lt_succ r.isLt) t.val t.property⟩
  · rintro ⟨hc, hd, h⟩
    exact ⟨hc, hd, fun r hr t ht => h ⟨r, Nat.lt_succ_of_le hr⟩ ⟨t, ht⟩⟩

/-- 定理 1.2 中导数上确界与三阶导数总变差之和的精确条件。 -/
theorem bvHyp_iff_maxJet {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ} :
    BVHyp B f ↔ StrictConvexOn ℝ unitSeg f ∧ ContDiffOn ℝ 3 f unitSeg ∧
      maxJet 3 f + eVariationOn (jet 3 f) unitSeg ≤ ENNReal.ofReal B := by
  constructor
  · rintro ⟨M, hM, hMB, hreg, hv⟩
    obtain ⟨hc, hd, hm⟩ := (regular_iff_maxJet hM).mp hreg
    refine ⟨hc, hd, (add_le_add hm hv).trans_eq ?_⟩
    rw [← ENNReal.ofReal_add hM (sub_nonneg.mpr hMB), add_sub_cancel]
  · rintro ⟨hc, hd, hsum⟩
    have hm : maxJet 3 f ≤ ENNReal.ofReal B :=
      (le_add_of_nonneg_right (bot_le)).trans hsum
    have hfin : maxJet 3 f ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm
    refine ⟨(maxJet 3 f).toReal, ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hB hm,
      (regular_iff_maxJet ENNReal.toReal_nonneg).mpr ⟨hc, hd, ?_⟩, ?_⟩
    · exact (ENNReal.ofReal_toReal hfin).symm.le
    rw [ENNReal.ofReal_sub B ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    exact ENNReal.le_sub_of_add_le_left hfin hsum

end ConvexGraph
