import ConvexGraph.Direction
import ConvexGraph.Reduced
import ConvexGraph.BVTube

/-!
# Lemma 5.1. Reduced rational approximation to the initial slope

In the Lipschitz case we can set the Taylor scale equal to the actual span h.
The group may be taken from any subset of the hits, in particular the curvature
bin used in the paper. Neither the denominator nor the error uses H in place of h.
-/

namespace ConvexGraph

open Groups Packing

private theorem fraction_in_bin {N H h ρ κ M : ℝ} {T : Tube} {r s : ℤ}
    (hn : 0 < N) (hm : 0 < M) (hh : 0 ≤ h) (hhH : h ≤ H)
    (hρ : 0 < ρ) (hlo : ρ ≤ κ) (hhi : κ ≤ 2*ρ) (hk : κ ≤ 1)
    (hq : T.q ≤ 5 * κ * h ^ 2 / N)
    (hp : (T.P + |T.γ| * T.q) * κ ≤ 5 * h ^ 2 / N)
    (hsmall : 4 * (10 * M * H ^ 2 / N) ≤ 1)
    (hunit : ∃ u v : ℤ, |r*v-s*u| = 1)
    (hr : |(r : ℝ)| ≤ M * (T.P + |T.γ| * T.q))
    (hs : |(s : ℝ) - (r : ℝ) * T.σ| ≤ M * T.q) :
    ∃ r s : ℤ, 1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 10 * M * h^2 / (N * ρ) ∧ IsCoprime r s ∧
      |T.σ - (s : ℝ) / r| ≤ 10 * M * ρ * h^2 / ((r : ℝ) * N) := by
  have hP := T.P_pos
  have hq₀ := T.q_pos
  have hR : |(r : ℝ)| ≤ 10 * M * h^2 / (N*ρ) := by
    refine hr.trans ?_
    rw [← div_div, le_div_iff₀ hρ]
    calc
      _ = M * ((T.P + |T.γ| * T.q) * ρ) := mul_assoc _ _ _
      _ ≤ M * (5 * h ^ 2 / N) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlo (by positivity)).trans hp) hm.le
      _ = 5 * M * h ^ 2 / N := by ring
      _ ≤ _ := by gcongr; norm_num
  have hA : |(s : ℝ) - (r : ℝ) * T.σ| ≤ 10 * M * ρ * h^2 / N := by
    calc
      _ ≤ M * (5 * κ * h^2 / N) := hs.trans (mul_le_mul_of_nonneg_left hq hm.le)
      _ ≤ M * (5 * (2 * ρ) * h^2 / N) := by gcongr
      _ = _ := by ring
  have ha : 10 * M * ρ * h^2 / N < 1 := by
    refine lt_of_le_of_lt ?_ (show 10 * M * H^2 / N < 1 by linarith only [hsmall])
    exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_of_le_one_right (by positivity) (hlo.trans hk))
      (pow_le_pow_left₀ hh hhH 2) (sq_nonneg _) (by positivity)) hn.le
  obtain ⟨a,b,ha',ha'',hc,he⟩ := reduced_direction hunit hR hA ha
  exact ⟨a,b,ha',ha'',hc,he.trans_eq (by rw [div_div, mul_comm N])⟩

/-- **Lemma 5.1.** Only η is used to select the constants, D, j, and
the large-N threshold. The size of a group can be any L > D*j.
Here ρ may be the starting curvature or its dyadic lower endpoint. -/
theorem lemma_5_1 {η : ℝ} (hη : 0 < η) :
    ∃ (D j : ℕ) (C N₀ : ℝ), 2 ≤ D ∧ D < j ∧ 0 < C ∧ 2 ≤ N₀ ∧
    ∀ τ : ℝ, η < τ / 10 → ∀ N ≥ N₀, ∀ f : ℝ → ℝ, LipHyp 1 f →
    ∀ S ⊆ hits f N, ∀ L > D*j, ∀ i ∈ short S L (N ^ (1 / 2 - τ)),
      let t := param S L N i
      let h := Groups.span S L i
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ jet 2 f t → jet 2 f t ≤ 2 * ρ →
        ∃ r s : ℤ, 1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ C * N^η * h^2 / (N * ρ) ∧ IsCoprime r s ∧
          |jet 1 f t - (s : ℝ) / r| ≤ C * N^η * ρ * h^2 / ((r : ℝ) * N) := by
  let δ := 2 * η
  have hδ : 0 < δ := by unfold δ; positivity
  have hηδ : η < δ := by unfold δ; linarith
  have hb : (1 : ℝ) ≤ 5 := by norm_num
  obtain ⟨D,hD,N₁,hvol⟩ :=
    small_volume_eventually (show 0 < (7 * δ / 2) / 4 by positivity) hb
  obtain ⟨j,K,hj,hK,hpack⟩ := packed_group D hD hη hb
  let C := 10 * (2 * Tube.loss D K)
  have hl := Tube.loss_pos (show 0 < D by omega) hK
  have hC : 0 < C := by unfold C; positivity
  refine ⟨D,j,C,max 2 (max N₁ (max ((4 : ℝ)^δ⁻¹) (Counting.scaleThreshold C δ))),
    hD,hj,hC,le_max_left _ _,?_⟩
  intro τ hτ N hbig f hf S hS L hL i hi t h ρ hρ hlo hhi
  obtain ⟨hn₂,hN₁,h₄,hscale⟩ := (show 2 ≤ N ∧ _ ∧ _ ∧ _ by
    simpa only [max_le_iff] using hbig)
  have hn : 1 ≤ N := by linarith
  have hn₀ := zero_lt_one.trans_le hn
  have hL₃ : 3 ≤ L := by
    have := Nat.mul_le_mul hD (show 1 ≤ j by omega)
    omega
  let H := N ^ (1 / 2 - δ)
  have hH₀ : 0 < H := Real.rpow_pos_of_pos hn₀ _
  have hh : 0 ≤ h := zero_le_one.trans (span_ge_one (by omega) i)
  have hhH : h ≤ H := (Finset.mem_filter.mp hi).2.trans
    (Real.rpow_le_rpow_of_exponent_le hn (by unfold δ; linarith))
  have hδ' : 4 ≤ N ^ δ := by
    have := Real.rpow_le_rpow (by positivity) h₄ hδ.le
    rwa [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 4) hδ.ne'] at this
  have hH : 4 * H ≤ Real.sqrt N := by
    unfold H
    rw [Real.rpow_sub hn₀, ← Real.sqrt_eq_rpow, ← mul_div_assoc,
      div_le_iff₀ (Real.rpow_pos_of_pos hn₀ _), mul_comm 4]
    exact mul_le_mul_of_nonneg_left hδ' (Real.sqrt_nonneg _)
  have hcurv : 1 / Real.sqrt N < jet 2 f t :=
    subset_short_curvature hn₀ hL₃ (show H ≤ Real.sqrt N by linarith) hf.1 hS
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hhH⟩)
  have hH' : 4 * h ≤ jet 2 f t * N := by
    have hs := Real.sqrt_pos_of_pos hn₀
    calc
      _ ≤ Real.sqrt N := by linarith
      _ = 1 / Real.sqrt N * (Real.sqrt N) ^ 2 := by field_simp
      _ = 1 / Real.sqrt N * N := by rw [Real.sq_sqrt hn₀.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcurv.le hn₀.le
  obtain ⟨T,hσ,ht,hqp,hhp,hq,hp⟩ := exists_subset_tube hn₀ hf.1 (by omega) hS i
    (le_refl h) hH' (hf.subset_oscillation hn₀ hS i)
  have hqP : T.q * T.P ≤ 5 * N ^ (-(7 * δ / 2)) := by
    refine hqp.trans (le_trans ?_ (scale_saving hn hδ))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh hhH 4) (by norm_num)) (sq_nonneg _)
  obtain ⟨hu,hs⟩ := hvol N hN₁ _ _ (mul_pos T.q_pos T.P_pos)
    (by rwa [show 4 * (7 * δ / 2 / 4) = 7 * δ / 2 by ring]) (div_pos T.h_pos T.P_pos) hhp
  have hex (k : Fin L) : ∃ y : ℤ, N * f ((point S L i k : ℝ) / N) = (y : ℝ) :=
    ((mem_hits hn₀.le).mp (hS (point_mem i k))).2
  choose Y hy using hex
  have hpacked := hpack T N f (point S L i) Y hn hu hhp hs hf.1.1
    (point_strictMono i).injective (fun k => hS (point_mem i k)) hy
    (by rwa [Fintype.card_fin]) (fun k => ht k _ (hy k))
  obtain ⟨r,s,hunit,hr,herr⟩ := primitive_of_packed hη hK hn hpacked
  have hk : jet 2 f t ≤ 1 :=
    (le_abs_self _).trans (hf.1.2.2 2 (by decide) t (hit_mem_unitSeg hn₀ (hS (start_mem i))))
  have hsmall := (Counting.scale_conditions hn hη.le hηδ hscale).2
  unfold C at hsmall ⊢
  rw [mul_assoc 10 _ (N^η)] at hsmall ⊢
  have hresult := fraction_in_bin hn₀ (by positivity) hh hhH hρ hlo hhi hk hq hp hsmall
    hunit hr herr
  rw [hσ] at hresult
  exact hresult

end ConvexGraph
