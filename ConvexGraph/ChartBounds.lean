import ConvexGraph.ArcChart

/-!
# §8.2. Smoothness, positive curvature and uniform decay on the cells

The rescaled coordinates stay in a compact subinterval of the model domain.
There are only three possible ratios of successive widths, so a single
constant bounds each fixed derivative order on every rescaled cell.
-/

namespace ConvexGraph.Endpoint

open Set Filter Topology
open scoped ContDiff

theorem chart_smooth (i : ℕ) {t : ℝ} (ht : t ∈ cell i) :
    ContDiffAt ℝ ∞ (chart i) t := by
  have hc : ContDiffAt ℝ ∞ (coord i) t :=
    (contDiffAt_id.sub contDiffAt_const).div_const _
  have hm := (model_spec i).1.contDiffAt (Ioi_mem_nhds (coord_gt ht))
  exact contDiffAt_const.add (contDiffAt_const.mul (hm.comp t hc))

private theorem chart_deriv (i r : ℕ) (hr : 0 < r) (t : ℝ) :
    iteratedDeriv r (chart i) t = a i * width i * ((width i ^ 2)⁻¹)^r *
      iteratedDeriv r (model (ratio i)) (coord i t) :=
  scaled_deriv _ _ _ _ _ (width_pos i) r hr t

theorem chart_curved (i : ℕ) {t : ℝ} (ht : t ∈ cell i) :
    0 < deriv (deriv (chart i)) t := by
  have he := chart_deriv i 2 (by decide) t
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one,
    iteratedDeriv_succ (n := 1), iteratedDeriv_one] at he
  rw [he]
  have ha := a_pos i
  have hw := width_pos i
  exact mul_pos (by positivity) ((model_spec i).2.1 _ (coord_gt ht))

private theorem model_bound (r : ℕ) :
    ∃ B : ℝ, ∀ i : ℕ, ∀ z ∈ Icc (-13/4 : ℝ) 1, |iteratedDeriv r (model (ratio i)) z| ≤ B := by
  have hfin : (range ratio).Finite := by
    refine (show ({1, 1/2, 1/4} : Set ℝ).Finite by simp).subset ?_
    rintro _ ⟨i, rfl⟩
    simpa only [mem_insert_iff, mem_singleton_iff] using ratio_cases i
  letI := hfin.fintype
  have hb (θ : range ratio) :
      ∃ C : ℝ, ∀ z ∈ Icc (-13/4 : ℝ) 1, |iteratedDeriv r (model θ) z| ≤ C := by
    obtain ⟨_, i, rfl⟩ := θ
    have hc : ContDiffOn ℝ ∞ (iteratedDeriv r (model (ratio i))) (Ioi (-7/2)) := by
      induction r with
      | zero => rw [iteratedDeriv_zero]; exact (model_spec i).1
      | succ r ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv_of_isOpen isOpen_Ioi (by simp)
    have hs : Icc (-13/4 : ℝ) 1 ⊆ Ioi (-7/2) :=
      fun _ hz => lt_of_lt_of_le (by norm_num) hz.1
    simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn.mono hs)
  choose C hC using hb
  obtain ⟨B,hB⟩ := Finite.exists_le C
  exact ⟨B, fun i z hz => (hC ⟨ratio i,i,rfl⟩ z hz).trans (hB _)⟩

theorem chart_tail (r : ℕ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ i ≥ n, ∀ t ∈ cell i, |iteratedDeriv r (chart i) t| < ε := by
  obtain ⟨B,hB⟩ := model_bound r
  have hl := (width_decay r).mul_const B
  rw [zero_mul] at hl
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hε))
  refine ⟨n, ?_⟩
  intro i hi t ht
  have ha := a_pos i
  have hw := width_pos i
  have hp : 0 < a i * width i * ((width i ^ 2)⁻¹)^r := by positivity
  rw [chart_deriv i r hr, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (hB i _ (coord_mem ht)) hp.le).trans_lt (hn i hi)

end ConvexGraph.Endpoint
