import ConvexGraph.C3Scale
import ConvexGraph.C3Count
import ConvexGraph.C3Tube
import ConvexGraph.Direction
import ConvexGraph.Paper

/-!
# Theorem 9.1 on strictly convex C³ graphs

No variation bound occurs here. The unsheared tube gives two separate
bounds on a denominator, which together keep the extra N^(1/7) under control.
-/

namespace ConvexGraph

open Groups Packing Counting

theorem c3_normalized (τ : ℝ) (hτ : 0 < τ) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : ℝ → ℝ, Regular 3 1 f → ∀ N : ℝ, 2 ≤ N →
      (count f N : ℝ) ≤ B * N ^ (4/7 + τ) := by
  let η := τ / 4
  have hη : 0 < η := by unfold η; positivity
  have hτη : 2*η < τ := by unfold η; linarith
  obtain ⟨D,j,K,N₀,hD,hj,hK,_,hpack⟩ :=
    packed_full_group (show 0 < 7*τ/2 by positivity) hη (le_refl 1)
  obtain ⟨C,hC,hdir⟩ := packedDirectionEstimate D j η K hD hj hη hK
  let B := max 1 C
  have hB : 1 ≤ B := le_max_left _ _
  let L := D*j+1
  have hL : 3 ≤ L := by
    have := Nat.mul_le_mul hD (show 1 ≤ j by omega)
    unfold L
    omega
  let T := max N₀ ((8*B^2) ^ (τ - 2*η)⁻¹)
  have ht : 0 ≤ T := le_max_of_le_right (Real.rpow_nonneg (by positivity) _)
  let A := (L : ℝ) * (1768 * B^2 * logConstant (τ - 2*η) + 2)
  refine ⟨max (T+1) A, lt_max_of_lt_left (by positivity), ?_⟩
  intro f hf N hN
  have hn : 1 ≤ N := by linarith
  have hn₀ := zero_lt_one.trans_le hn
  rcases le_total N T with hsmall | hbig
  · have hc : (count f N : ℝ) ≤ (⌊N⌋₊ : ℝ) + 1 := by exact_mod_cast count_le f N
    have h1 := (Nat.floor_le hn₀.le).trans hsmall
    have hpow : 1 ≤ N ^ (4/7 + τ) := Real.one_le_rpow hn (by positivity)
    exact (hc.trans (add_le_add_left h1 1)).trans
      ((le_mul_of_one_le_right (by positivity : 0 ≤ T+1) hpow).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  let H := N ^ (3 / 7 - τ)
  let M := B * N ^ η
  obtain ⟨hb₀,hb₁⟩ := max_le_iff.mp hbig
  obtain ⟨hshort,hM,hMH,hs,ha⟩ := c3_scales hn hη hτη hB hb₁
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hH : 0 < H := Real.rpow_pos_of_pos hn₀ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (T+1) A) (by positivity))
  unfold A
  rw [mul_assoc (L : ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c3_sum hn hη hτη hB) (Nat.cast_nonneg L))
  apply count_c3_directions hf hn hL hH hshort hM hMH hs
  intro i hi t h
  obtain ⟨U,hσ,htube,hqp,hhp,hq,hγ,hp,hρ⟩ := c3_tube hn hf hL hτ hi
  obtain ⟨Y,_,hpacked⟩ := hpack L (Nat.lt_succ_self _) N hb₀ f hf.1 i U hqp hhp htube
  obtain ⟨r,s,hne,hr,her⟩ := hdir N hn U L _ Y hpacked
  rw [hγ, abs_zero, zero_mul, add_zero] at hr
  have hCM : C * N^η ≤ M := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hh : 0 ≤ h := zero_le_one.trans (span_ge_one (by omega) i)
  have hhH : h ≤ H := (Finset.mem_filter.mp hi).2
  have hκ : jet 2 f t ≤ 1 :=
    (le_abs_self _).trans (hf.2.2 2 (by decide) t (param_mem hn₀ i))
  have hκ' : 0 ≤ jet 2 f t := (show 0 ≤ 1 / Real.sqrt N by positivity).trans
    (short_curvature hn₀ hL (hshort.trans (half_le_self (Real.sqrt_nonneg N))) hf hi).le
  have hq' : U.q ≤ H^2 / N := hq.trans (div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (sq_nonneg h) hκ).trans (pow_le_pow_left₀ hh hhH 2)) hn₀.le)
  have he : M * U.q < 1 := by
    refine lt_of_le_of_lt ?_ ha
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq' hm.le
  obtain ⟨r',s',hr',hrp,he'⟩ := positive_direction hne
    (hr.trans (mul_le_mul_of_nonneg_right hCM U.P_pos.le))
    (her.trans (mul_le_mul_of_nonneg_right hCM U.q_pos.le)) he
  rw [hσ] at he'
  refine ⟨r',s',hr',hrp.trans (mul_le_mul_of_nonneg_left (hp.trans hhH) hm.le),?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right hrp hκ').trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hρ hm.le
  · exact (he'.trans (mul_le_mul_of_nonneg_left hq hm.le)).trans_eq (by ring)

/-- Theorem 9.1 for general B, uniformly in the function and real dilation. -/
theorem theorem_9_1 : MainC3 := by
  intro B hB ε hε
  obtain ⟨b,hb⟩ := exists_nat_gt B
  have hb₁ := hB.trans hb.le
  have hb₀ := zero_lt_one.trans_le hb₁
  have hbn : 0 < b := by exact_mod_cast hb₀
  obtain ⟨K,hK,hcount⟩ := c3_normalized ε hε
  refine ⟨K * (b : ℝ) ^ (4 / 7 + ε), by positivity, ?_⟩
  intro f hf N hN
  have hn : 0 < N := by linarith
  have hbn' := hN.trans (le_mul_of_one_le_left hn.le hb₁)
  refine (Nat.cast_le.mpr (count_rescale f hn b hbn)).trans
    ((hcount _ (hf.div_const hb₀ hb.le) _ hbn').trans_eq ?_)
  rw [Real.mul_rpow hb₀.le hn.le, mul_assoc]

/-- Theorem 9.1 with the original integer abscissae and derivative supremum. -/
theorem theorem_9_1_explicit (B : ℝ) (hB : 1 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ, StrictConvexOn ℝ unitSeg f →
      ContDiffOn ℝ 3 f unitSeg → maxJet 3 f ≤ ENNReal.ofReal B →
      ∀ N : ℝ, 2 ≤ N → ((latticeAbscissae f N).ncard : ℝ) ≤ C * N ^ (4 / 7 + ε) := by
  obtain ⟨C,hC,h⟩ := theorem_9_1 B hB ε hε
  refine ⟨C,hC,?_⟩
  intro f hc hd hm N hN
  rw [ncard_latticeAbscissae f (by linarith : 0 ≤ N)]
  exact h f ((regular_iff_maxJet (zero_le_one.trans hB)).mpr ⟨hc,hd,hm⟩) N hN

end ConvexGraph
