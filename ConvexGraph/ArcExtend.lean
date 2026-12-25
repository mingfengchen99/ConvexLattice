import ConvexGraph.Rescale
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# §8.2. 在右端点光滑延拓并归一化

一阶导数在 1 左侧有界，因此原函数在该处有有限左极限。
以它作为函数值，将每个正阶导数在 1 处补为 0。
逐阶使用单侧导数延拓定理后，在闭区间上统一控制前四阶导数和函数值。
-/

noncomputable section

open scoped ContDiff Topology NNReal
open Set Filter

namespace ConvexGraph.Endpoint

private theorem left_limit_exists {δ : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioo (-δ) 1)) (hδ : 0 < δ)
    (h₁ : Tendsto (deriv g) (𝓝[<] (1:ℝ)) (𝓝 0)) :
    ∃ c, Tendsto g (𝓝[<] (1:ℝ)) (𝓝 c) := by
  have he : {t | ‖deriv g t‖₊ < 1} ∈ 𝓝[<] (1:ℝ) :=
    h₁.nnnorm.eventually (gt_mem_nhds (by simp))
  obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhdsLT (show -δ < 1 by linarith)) he)
  have hlip : LipschitzOnWith 1 g (Ioo a 1) := by
    refine (convex_Ioo a 1).lipschitzOnWith_of_nnnorm_deriv_le ?_ ?_
    · intro t ht
      exact (hg.contDiffAt (isOpen_Ioo.mem_nhds (hs ht).1)).differentiableAt (by simp)
    · intro t ht
      exact le_of_lt (hs ht).2
  exact cauchy_map_iff_exists_tendsto.mp
    ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hlip.uniformContinuousOn
      (le_principal_iff.mpr (Ioo_mem_nhdsLT ha)))

/-- 每阶导数在右端点的指定值。 -/
private def endpointJet (g : ℝ → ℝ) (c : ℝ) (r : ℕ) :=
  Function.update (iteratedDeriv r g) 1 (if r = 0 then c else 0)

private theorem endpointJet_eq {g : ℝ → ℝ} {c : ℝ} (r : ℕ) {t : ℝ} (ht : t < 1) :
    endpointJet g c r t = iteratedDeriv r g t :=
  Function.update_of_ne ht.ne _ _

private theorem endpointJet_eventuallyEq {g : ℝ → ℝ} {c : ℝ} (r : ℕ) {t : ℝ} (ht : t < 1) :
    endpointJet g c r =ᶠ[𝓝 t] iteratedDeriv r g := by
  filter_upwards [gt_mem_nhds ht] with x hx using endpointJet_eq _ hx

private theorem endpointJet_hasDeriv {δ c : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioo (-δ) 1)) (hδ : 0 < δ)
    (hval : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 c))
    (hlim : ∀ r : ℕ, 0 < r → Tendsto (iteratedDeriv r g) (𝓝[<] (1:ℝ)) (𝓝 0))
    (r : ℕ) (t : ℝ) (ht : t ∈ unitSeg) :
    HasDerivWithinAt (endpointJet g c r) (endpointJet g c (r+1) t) unitSeg t := by
  have hc : ContDiffOn ℝ ∞ (iteratedDeriv r g) (Ioo (-δ) 1) := by
    induction r with
    | zero => rwa [iteratedDeriv_zero]
    | succ r ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioo (by simp)
  have hder (x : ℝ) (hx : x ∈ Ioo (-δ) 1) :
      HasDerivAt (endpointJet g c r) (iteratedDeriv (r+1) g x) x := by
    rw [iteratedDeriv_succ]
    have hd := (hc.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)
    exact hd.hasDerivAt.congr_of_eventuallyEq (endpointJet_eventuallyEq _ hx.2)
  rcases ht.2.eq_or_lt with heq | hlt
  · subst t
    have hs : Ioo (-δ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT (by linarith)
    have hd : DifferentiableOn ℝ (endpointJet g c r) (Ioo (-δ) 1) :=
      fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
    have hv : Tendsto (iteratedDeriv r g) (𝓝[<] (1:ℝ)) (𝓝 (endpointJet g c r 1)) := by
      cases r with
      | zero => simpa [endpointJet] using hval
      | succ k => simpa [endpointJet] using hlim (k+1) (Nat.succ_pos k)
    have hcont : ContinuousWithinAt (endpointJet g c r) (Ioo (-δ) 1) 1 := by
      apply Tendsto.mono_left _ (nhdsWithin_mono _ Ioo_subset_Iio_self)
      apply hv.congr'
      filter_upwards [hs] with x hx using (endpointJet_eq _ hx.2).symm
    rw [show endpointJet g c (r+1) 1 = 0 by simp [endpointJet]]
    apply HasDerivWithinAt.mono _ Icc_subset_Iic_self
    refine hasDerivWithinAt_Iic_of_tendsto_deriv hd hcont hs ?_
    apply (hlim _ (Nat.succ_pos r)).congr'
    filter_upwards [hs] with x hx using (hder x hx).deriv.symm
  · rw [endpointJet_eq _ hlt]
    exact (hder t ⟨(neg_lt_zero.mpr hδ).trans_le ht.1, hlt⟩).hasDerivWithinAt

private theorem scaled_jets {G : ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G unitSeg) :
    ∃ d : ℕ, 0 < d ∧ ∀ r : ℕ, r ≤ 4 → ∀ t ∈ unitSeg,
      |jet r (fun x => G x / d) t| ≤ 1 := by
  have hb (r : Fin 5) : ∃ C : ℝ, ∀ t ∈ unitSeg, ‖jet r.val G t‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((contDiffOn_infty.mp hG r.val).continuousOn_iteratedDerivWithin
        le_rfl (uniqueDiffOn_Icc zero_lt_one))
  choose C hC using hb
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  obtain ⟨d, hd⟩ := exists_nat_gt (max 0 B)
  have hd' := (le_max_left _ _).trans_lt hd
  refine ⟨d, by exact_mod_cast hd', ?_⟩
  intro r hr t ht
  let i : Fin 5 := ⟨r, Nat.lt_succ_of_le hr⟩
  rw [jet_div_const, abs_div, abs_of_pos hd', div_le_one hd', ← Real.norm_eq_abs]
  exact (hC i t ht).trans ((hB (Set.mem_range_self i)).trans ((le_max_right _ _).trans hd.le))

/-- §8.2. 正阶导数的消失蕴含函数左极限存在并给出光滑延拓。
取固定的正整数作纵向伸缩，得到四阶范数至多为 1 的严格凸函数。 -/
theorem extend_and_scale {δ : ℝ} (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-δ) 1)) (hδ : 0 < δ)
    (hp : ∀ t ∈ Set.Ico (0:ℝ) 1, 0 < deriv (deriv g) t)
    (hlim : ∀ r : ℕ, 0 < r → Tendsto (iteratedDeriv r g) (𝓝[<] (1:ℝ)) (𝓝 0)) :
    ∃ (G : ℝ → ℝ) (d : ℕ), 0 < d ∧ (∀ t ∈ Set.Ico (0:ℝ) 1, G t = g t) ∧
      let f := fun t => G t / d
      ContDiffOn ℝ ∞ f unitSeg ∧ Regular 4 1 f ∧ ∀ t ∈ Set.Ico (0:ℝ) 1, 0 < jet 2 f t := by
  obtain ⟨c, hval⟩ := left_limit_exists hg hδ
    (by simpa only [iteratedDeriv_one] using hlim 1 zero_lt_one)
  let G := endpointJet g c 0
  have hd := endpointJet_hasDeriv hg hδ hval hlim
  have hj (r : ℕ) : EqOn (jet r G) (endpointJet g c r) unitSeg := by
    induction r with
    | zero => simp [jet, G, EqOn]
    | succ r ih =>
      intro t ht
      rw [jet, iteratedDerivWithin_succ]
      exact ((hd r t ht).congr (fun _ hx => ih hx) (ih ht)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
  have hG : ContDiffOn ℝ ∞ G unitSeg := by
    apply contDiffOn_of_differentiableOn_deriv
    intro r _ t ht
    exact ((hd r t ht).congr (fun _ hx => hj r hx) (hj r ht)).differentiableWithinAt
  have he (t : ℝ) (ht : t < 1) : G =ᶠ[𝓝 t] g := by
    simpa only [iteratedDeriv_zero] using
      (endpointJet_eventuallyEq (g := g) (c := c) 0 ht)
  have hconv : StrictConvexOn ℝ unitSeg G := by
    apply strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hG.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [← iteratedDeriv_eq_iterate, (he t ht.2).iteratedDeriv_eq 2,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact hp t ⟨ht.1.le, ht.2⟩
  obtain ⟨d, hdp, hb⟩ := scaled_jets hG
  have hd' : (0 : ℝ) < d := by exact_mod_cast hdp
  have hf := hG.div_const (d : ℝ)
  refine ⟨G, d, hdp, fun t ht => (he t ht.2).eq_of_nhds, hf,
    ⟨⟨hconv.1, ?_⟩, contDiffOn_infty.mp hf 4, hb⟩, ?_⟩
  · intro x hx y hy hxy a b ha hb' hab
    have h := div_lt_div_of_pos_right (hconv.2 hx hy hxy ha hb' hab) hd'
    simpa only [smul_eq_mul, add_div, mul_div_assoc] using h
  · intro t ht
    rw [jet_div_const]
    change 0 < jet 2 G t / d
    rw [hj 2 (show t ∈ unitSeg from ⟨ht.1, ht.2.le⟩),
      endpointJet_eq _ ht.2, iteratedDeriv_succ, iteratedDeriv_one]
    exact div_pos (hp t ht) hd'

end ConvexGraph.Endpoint
