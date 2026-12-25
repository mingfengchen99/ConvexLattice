import ConvexGraph.ArcCover
import ConvexGraph.ChartMatch
import ConvexGraph.ChartBounds
import ConvexGraph.ArcExtend
import ConvexGraph.ArcLower
import ConvexGraph.Paper

/-!
# Proposition 8.1. A fixed smooth strictly convex graph with many lattice points

The curve and the vertical normalization are chosen once before the dilation.
Only the middle halves of the original parabolic arcs enter the count.
-/

open scoped ContDiff
open Set Filter Topology

namespace ConvexGraph

namespace Endpoint

/-- Smoothness and positive curvature are local on the cell cover.
Approaching 1 from below takes the cell index to infinity. -/
theorem assembled_curve :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Ioo (-margin) 1) ∧
      (∀ t ∈ Ico (0:ℝ) 1, 0 < deriv (deriv g) t) ∧
      (∀ r : ℕ, 0 < r → Tendsto (iteratedDeriv r g) (𝓝[<] (1:ℝ)) (𝓝 0)) ∧
      (∀ i : ℕ, ∀ {t : ℝ}, t ∈ cell i → g t = chart i t) := by
  obtain ⟨g,hg⟩ := glue chart chart_match
  refine ⟨g,?_,?_,?_,fun i _ ht => (hg i ht).eq_of_nhds⟩
  · intro t ht
    obtain ⟨i,hi⟩ := cover ht
    exact ((chart_smooth i hi).congr_of_eventuallyEq (hg i hi)).contDiffWithinAt
  · intro t ht
    obtain ⟨i,hi⟩ := cover (show t ∈ Ioo (-margin) 1 from
      ⟨lt_of_lt_of_le (neg_neg_of_pos margin_pos) ht.1,ht.2⟩)
    rw [(hg i hi).deriv.deriv.eq_of_nhds]
    exact chart_curved i hi
  · intro r hr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := chart_tail r hr hε
    filter_upwards [tail_cells n] with t ht
    obtain ⟨i,hin,hi⟩ := ht
    rw [Real.dist_eq, sub_zero, (hg i hi).iteratedDeriv_eq r]
    exact hn i hin t hi

/-- The extension at 1 leaves the entire reserved parameter segment unchanged. -/
theorem normalized_arcs :
    ∃ (G : ℝ → ℝ) (d : ℕ), 0 < d ∧
      (∀ i : ℕ, ∀ s : ℝ, width i / 4 ≤ s → s ≤ 3 * width i / 4 →
        G (X i + arcX (width i) s) = Y i - a i * s) ∧
      let f := fun t => G t / d
      ContDiffOn ℝ ∞ f unitSeg ∧ Regular 4 1 f ∧ ∀ t ∈ Ico (0:ℝ) 1, 0 < jet 2 f t := by
  obtain ⟨g,hg,hp,hlim,hchart⟩ := assembled_curve
  obtain ⟨G,d,hd,he,hf⟩ := extend_and_scale g hg margin_pos hp hlim
  refine ⟨G,d,hd,?_,hf⟩
  intro i s hl hu
  obtain ⟨hcell,hmid⟩ := chart_middle i s hl hu
  have hw := width_pos i
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hl
  have hx : 0 ≤ X i := X_zero ▸ X_strict.monotone (Nat.zero_le i)
  have hz : X i + arcX (width i) s ∈ Ico (0:ℝ) 1 :=
    ⟨by unfold arcX; positivity, (cell_sub hcell).2⟩
  exact (he _ hz).trans ((hchart i hcell).trans hmid)

end Endpoint

open Endpoint

/-- **Proposition 8.1.** A single smooth strictly convex function works at
infinitely many distinct perfect squares. The second derivative stays
positive at every point of [0,1), and the first five sup norms are ≤ 1. -/
theorem proposition_8_1 :
    ∃ f : ℝ → ℝ, StrictConvexOn ℝ unitSeg f ∧ ContDiffOn ℝ ∞ f unitSeg ∧
      (∀ t ∈ Ico (0:ℝ) 1, 0 < jet 2 f t) ∧ maxJet 4 f ≤ ENNReal.ofReal 1 ∧
      ∃ c : ℝ, 0 < c ∧
        {n : ℕ | IsSquare n ∧ 1 < Real.log (n : ℝ) ∧
          c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ)) ≤
            ((latticeAbscissae f n).ncard : ℝ)}.Infinite := by
  obtain ⟨G,d,hd,hmid,hs,hreg,hp⟩ := normalized_arcs
  obtain ⟨c,hc,h⟩ := arc_lower G X Y X_zero Y_zero X_step Y_step
    (fun i => (X_lt_one i).le) hmid d hd
  refine ⟨fun z => G z / d,hreg.1,hs,hp,((regular_iff_maxJet zero_le_one).mp hreg).2.2,
    c,hc,Set.infinite_of_forall_exists_gt ?_⟩
  intro n
  obtain ⟨l,hl,hlog,hbound⟩ := h n
  refine ⟨l^2,⟨⟨l,pow_two l⟩,?_⟩,hl⟩
  rw [Nat.cast_pow, ncard_latticeAbscissae _ (sq_nonneg _)]
  exact ⟨hlog,hbound⟩

end ConvexGraph
