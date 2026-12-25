import ConvexGraph.Assembly
import ConvexGraph.Shear

/-!
# §§3.1, 7 · 从好短组构造切变管

取真实跨度 h，ρ = f''(X₀/N)，q = ρh²/(2N)，P = 4Hh/(ρN)。
这里 H ≥ h。所得 qP ≤ 2H⁴/N² 仍有原文的完整幂次节省。
-/

namespace ConvexGraph

open Groups Packing Set

private theorem tube_scales {ρ N c H h : ℝ} (hN : 0 < N) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1) (hc : |c| ≤ 1) (hh : 1 ≤ h) (hhH : h ≤ H) (hH : 4 * H ≤ ρ * N) :
    let q := ρ / (2 * N) * h ^ 2
    let P := 4 * H * h / (ρ * N)
    let γ := c / (3 * ρ ^ 2)
    P ≤ h ∧ q * P ≤ 2 * H ^ 4 / N ^ 2 ∧ h / P ≤ 5 * N ∧
      q ≤ 5 * ρ * h ^ 2 / N ∧ (P + |γ| * q) * ρ ≤ 5 * H ^ 2 / N := by
  intro q P γ
  have hh₀ := zero_lt_one.trans_le hh
  have hH₀ := hh₀.trans_le hhH
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show P = 4 * H * h / (ρ * N) from rfl, div_le_iff₀ (mul_pos hρ hN), mul_comm h]
    exact mul_le_mul_of_nonneg_right hH hh₀.le
  · calc
      q * P = 2 * H * h ^ 3 / N ^ 2 := by unfold q P; field_simp; norm_num
      _ ≤ 2 * H * H ^ 3 / N ^ 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh₀.le hhH 3) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  · calc
      h / P = ρ / (4 * H) * N := by unfold P; field_simp
      _ ≤ 5 * N := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mpr (by linarith only [hh, hhH, hρ'])) hN.le
  · calc
      q = (1/2) * ρ * h ^ 2 / N := by unfold q; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hρ.le) (sq_nonneg _)) hN.le
  · calc
      (P + |γ| * q) * ρ = (4 * H * h + |c| * h ^ 2 / 6) / N := by
        unfold P γ q
        rw [abs_div, abs_of_pos (by positivity : 0 < 3 * ρ ^ 2)]
        field_simp
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hN.le
        linarith only [sq_nonneg H, mul_le_mul_of_nonneg_left hhH hH₀.le,
          mul_le_mul hc (pow_le_pow_left₀ hh₀.le hhH 2) (sq_nonneg _) zero_le_one]

variable {f : ℝ → ℝ} {N H τ : ℝ} {L : ℕ}

/-- 对任一曲率桶内的完整短组，三角形估计仍给出首点曲率下界。 -/
theorem subset_short_curvature {S : Finset ℕ} (hN : 0 < N) (hL : 3 ≤ L)
    (hH : H ≤ Real.sqrt N) (hf : Regular 3 1 f) (hS : S ⊆ hits f N)
    {i : Index S L} (hi : i ∈ short S L H) :
    1 / Real.sqrt N < jet 2 f (param S L N i) := by
  let mid : Fin L := ⟨1, by omega⟩
  have h₁ : start S L i < point S L i mid :=
    point_strictMono i (Fin.mk_lt_mk.mpr (by decide : 0 < (1:ℕ)))
  have h₂ : point S L i mid < finish S L i :=
    point_strictMono i (Fin.mk_lt_mk.mpr (show 1 < L - 1 by omega))
  by_contra! h
  have hspan := low_curvature_span hN hf le_rfl (hS (start_mem i)) (hS (point_mem i mid))
    (hS (finish_mem i)) h₁ h₂ h
  exact hspan.not_ge (((Finset.mem_filter.mp hi).2).trans hH)

/-- Lipschitz 情形在每个桶上取 H = h。 -/
theorem LipHyp.subset_oscillation {S : Finset ℕ} (hf : LipHyp 1 f) (hN : 0 < N)
    (hS : S ⊆ hits f N) (i : Index S L) :
    ∀ t ∈ Icc (param S L N i) ((finish S L i : ℝ) / N),
      |jet 3 f t - jet 3 f (param S L N i)| ≤ Groups.span S L i / N := by
  have ha := hit_mem_unitSeg hN (hS (start_mem i))
  have hb := hit_mem_unitSeg hN (hS (finish_mem i))
  intro t ht
  unfold param at ht
  refine (hf.2 t (Icc_subset_Icc ha.1 hb.2 ht) _ ha).trans ?_
  rw [one_mul, abs_of_nonneg (sub_nonneg.mpr ht.1), Groups.span, sub_div]
  exact sub_le_sub ht.2 le_rfl

/-- 同一构造允许 H = h，且无需假设全局的变差上界。 -/
theorem exists_subset_tube {S : Finset ℕ} (hN : 0 < N) (hf : Regular 3 1 f) (hL : 2 ≤ L)
    (hS : S ⊆ hits f N) (i : Index S L) (hhH : Groups.span S L i ≤ H)
    (hH : 4 * H ≤ jet 2 f (param S L N i) * N)
    (hω : ∀ t ∈ Icc (param S L N i) ((finish S L i : ℝ) / N),
      |jet 3 f t - jet 3 f (param S L N i)| ≤ H / N) :
    let h := Groups.span S L i
    let t := param S L N i
    let ρ := jet 2 f t
    ∃ T : Tube, T.σ = jet 1 f t ∧
      (∀ k : Fin L, ∀ y : ℤ, N * f ((point S L i k : ℝ) / N) = (y : ℝ) →
        T.Contains 5 (point S L i k : ℤ) y) ∧
      T.q * T.P ≤ 2 * H ^ 4 / N ^ 2 ∧ T.h / T.P ≤ 5 * N ∧
      T.q ≤ 5 * ρ * h ^ 2 / N ∧ (T.P + |T.γ| * T.q) * ρ ≤ 5 * H ^ 2 / N := by
  intro h t ρ
  let c := jet 3 f t
  have ht : t ∈ unitSeg := hit_mem_unitSeg hN (hS (start_mem i))
  have hh : 1 ≤ h := span_ge_one hL i
  have hh₀ := zero_lt_one.trans_le hh
  have hH₀ := hh₀.trans_le hhH
  have hρ : 0 < ρ := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hH) hN.le
  have hρ' : ρ ≤ 1 := (le_abs_self _).trans (hf.2.2 2 (by decide) t ht)
  have hc : |c| ≤ 1 := hf.2.2 3 le_rfl t ht
  obtain ⟨hP, hqP, hhP, hq, hp⟩ := tube_scales hN hρ hρ' hc hh hhH hH
  let T : Tube := {
    X₀ := start S L i
    Y₀ := N * f t
    σ := jet 1 f t
    γ := c / (3 * ρ ^ 2)
    h := h
    q := ρ / (2 * N) * h ^ 2
    P := 4 * H * h / (ρ * N)
    q_pos := by positivity
    P_pos := by positivity
    P_le := hP }
  refine ⟨T, rfl, ?_, hqP, hhP, hq, hp⟩
  intro k y hy
  let X : ℝ := point S L i k
  let X₀ : ℝ := start S L i
  have hX : X₀ ≤ X := Nat.cast_le.mpr
    ((point_strictMono i).monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val)))
  have hX' : X ≤ (finish S L i : ℝ) := Nat.cast_le.mpr
    ((point_strictMono i).monotone (Fin.mk_le_mk.mpr (show k.val ≤ L - 1 by omega)))
  have hx : X - X₀ ≤ h := sub_le_sub hX' le_rfl
  have hω' : ∀ s ∈ Icc (X₀ / N) (X / N), |jet 3 f s - jet 3 f (X₀ / N)| ≤ H/N :=
    fun s hs => hω s ⟨hs.1, hs.2.trans (div_le_div_of_nonneg_right hX' hN.le)⟩
  obtain ⟨hu, he⟩ := shear_physical hf hN ht (hit_mem_unitSeg hN (hS (point_mem i k)))
    hX hx hhH hρ hH hω'
  have ha : T.q / T.h ^ 2 = ρ / (2 * N) :=
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hh₀.ne')
  unfold Tube.Contains
  rw [ha, Int.cast_natCast, ← hy]
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right (by norm_num) hh₀.le), he⟩

/-- 未预先按曲率分桶时的特例。 -/
theorem exists_group_tube (hN : 0 < N) (hf : Regular 3 1 f) (hL : 2 ≤ L)
    (i : Index (hits f N) L) (hhH : Groups.span (hits f N) L i ≤ H)
    (hH : 4 * H ≤ jet 2 f (param (hits f N) L N i) * N)
    (hω : ∀ t ∈ Icc (param (hits f N) L N i) ((finish (hits f N) L i : ℝ) / N),
      |jet 3 f t - jet 3 f (param (hits f N) L N i)| ≤ H / N) :
    let h := Groups.span (hits f N) L i
    let t := param (hits f N) L N i
    let ρ := jet 2 f t
    ∃ T : Tube, T.σ = jet 1 f t ∧ T.ContainsGroup 5 i ∧
      T.q * T.P ≤ 2 * H ^ 4 / N ^ 2 ∧ T.h / T.P ≤ 5 * N ∧
      T.q ≤ 5 * ρ * h ^ 2 / N ∧ (T.P + |T.γ| * T.q) * ρ ≤ 5 * H ^ 2 / N := by
  exact exists_subset_tube hN hf hL (Finset.Subset.refl _) i hhH hH hω

/-- 把局部变差转化为 Taylor 所需的振幅界。 -/
theorem GoodShort.oscillation (hN : 0 < N) (hH : 0 ≤ H) {i : Index (hits f N) L}
    (hi : GoodShort H i) :
    ∀ t ∈ Icc (param (hits f N) L N i) ((finish (hits f N) L i : ℝ) / N),
      |jet 3 f t - jet 3 f (param (hits f N) L N i)| ≤ H / N := by
  intro t ht
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he := (eVariationOn.edist_le _ ht ha).trans hi.2
  rwa [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff (div_nonneg hH hN.le)] at he

theorem scale_saving (hN : 1 ≤ N) (hτ : 0 < τ) :
    2 * (N ^ (1 / 2 - τ)) ^ 4 / N ^ 2 ≤ 5 * N ^ (-(7 * τ / 2)) := by
  have hn := zero_lt_one.trans_le hN
  calc
    _ = 2 * N ^ (-(4 * τ)) := by
      rw [mul_div_assoc, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_natCast N 2,
        ← Real.rpow_sub hn]
      norm_num
      ring_nf
    _ ≤ _ := mul_le_mul (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by positivity) (by norm_num)

/-- §§3.1、7 的统一结论。管的常数为 5，尺度阈值为 4^(1/τ)。 -/
theorem bvTubeEstimate : BVTubeEstimate := by
  intro τ hτ _
  refine ⟨5, (4 : ℝ) ^ τ⁻¹, by norm_num, ?_⟩
  intro N hbig hN f hf L hL i hi
  let H := N ^ (1 / 2 - τ)
  have hn : 1 ≤ N := by linarith
  have hn₀ := zero_lt_one.trans_le hn
  have hH₀ : 0 < H := Real.rpow_pos_of_pos hn₀ _
  have hτ' : 4 ≤ N ^ τ := by
    have := Real.rpow_le_rpow (by positivity) hbig hτ.le
    rwa [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 4) hτ.ne'] at this
  have hH : 4 * H ≤ Real.sqrt N := by
    unfold H
    rw [Real.rpow_sub hn₀, ← Real.sqrt_eq_rpow, ← mul_div_assoc,
      div_le_iff₀ (Real.rpow_pos_of_pos hn₀ _), mul_comm 4]
    exact mul_le_mul_of_nonneg_left hτ' (Real.sqrt_nonneg _)
  have hρ := short_curvature hn₀ hL (show H ≤ Real.sqrt N by linarith) hf.1 hi.1
  have hH' : 4 * H ≤ jet 2 f (param (hits f N) L N i) * N := by
    have hs := Real.sqrt_pos_of_pos hn₀
    calc
      _ ≤ Real.sqrt N := hH
      _ = 1 / Real.sqrt N * (Real.sqrt N) ^ 2 := by field_simp
      _ = 1 / Real.sqrt N * N := by rw [Real.sq_sqrt hn₀.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hρ.le hn₀.le
  obtain ⟨T, hσ, ht, hqP, hhP, hq, hp⟩ :=
    exists_group_tube hn₀ hf.1 (by omega) i (Finset.mem_filter.mp hi.1).2 hH'
      (hi.oscillation hn₀ hH₀.le)
  exact ⟨T, hσ, ht, hqP.trans (scale_saving hn hτ), hhP, hq, hp⟩

end ConvexGraph
