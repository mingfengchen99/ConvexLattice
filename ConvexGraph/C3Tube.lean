import ConvexGraph.BVTube

/-!
# §9 · 三阶连续可微曲线的二次近似

不作水平切变，取 γ = 0 和 P² = h³/(ρN)。
容许误差 aP² = h³/(2N²) 为 Taylor 余项上界的三倍，
由此可在体积估计和方向估计中统一取常数 1。
-/

namespace ConvexGraph

open Groups Packing Set

/-- 只用三阶导数的一致上界，不要求其有界变差。 -/
theorem c3_taylor {f : ℝ → ℝ} {N X₀ X h : ℝ} (hf : Regular 3 1 f) (hN : 0 < N)
    (ha : X₀ / N ∈ unitSeg) (hb : X / N ∈ unitSeg) (hX : X₀ ≤ X) (hh : X - X₀ ≤ h) :
    |N * f (X / N) - N * f (X₀ / N) - jet 1 f (X₀ / N) * (X - X₀) -
      jet 2 f (X₀ / N) / (2 * N) * (X - X₀) ^ 2| ≤ h ^ 3 / (6 * N ^ 2) := by
  have hω : ∀ t ∈ Icc (X₀ / N) (X / N),
      |jet 3 f t - jet 3 f (X₀ / N)| ≤ 2 * N / N := by
    intro t ht
    rw [mul_div_cancel_right₀ _ hN.ne']
    refine (abs_sub _ _).trans ?_
    linarith only [hf.2.2 3 le_rfl _ (Icc_subset_Icc ha.1 hb.2 ht), hf.2.2 3 le_rfl _ ha]
  obtain ⟨d,hd,_,he⟩ := physical_cubic hf hN ha hb hX hω
  have hx := sub_nonneg.mpr hX
  rw [he, add_sub_cancel_left, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 6 * N ^ 2),
    abs_pow, abs_of_nonneg hx, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (by positivity) hd).trans (pow_le_pow_left₀ hx hh 3))
    (by positivity)

private theorem c3_scales {N τ h ρ P : ℝ} (hN : 1 ≤ N) (hτ : 0 < τ)
    (hh : 1 ≤ h) (hh' : h ≤ N ^ (3 / 7 - τ)) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hcurv : h ≤ ρ * N) (hP : P ^ 2 = h ^ 3 / (ρ * N)) :
    let q := ρ / (2 * N) * h ^ 2
    P ≤ h ∧ q * P ≤ 1 * N ^ (-(7 * τ / 2)) ∧ h / P ≤ 1 * N ∧
    q ≤ ρ * h ^ 2 / N ∧ P * ρ ≤ N ^ (1 / 7 : ℝ) := by
  intro q
  have hn := zero_lt_one.trans_le hN
  have hh₀ := zero_lt_one.trans_le hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hh₀.le
    rw [hP, div_le_iff₀ (mul_pos hρ hn), pow_succ h 2]
    exact mul_le_mul_of_nonneg_left hcurv (sq_nonneg _)
  · rw [one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    calc
      (q * P)^2 = ρ / 4 * (h ^ 7 / N ^ 3) := by
        rw [mul_pow, hP]
        unfold q
        field_simp
        norm_num
      _ ≤ h ^ 7 / N ^ 3 := mul_le_of_le_one_left (by positivity) (by linarith only [hρ'])
      _ ≤ (N ^ (3 / 7 - τ)) ^ 7 / N ^ 3 := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hh₀.le hh' 7) (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_natCast N 3, ← Real.rpow_sub hn,
          ← Real.rpow_mul_natCast hn.le]
        norm_num
        ring_nf
  · rw [one_mul]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hn.le
    calc
      (h / P)^2 = ρ / h * N := by rw [div_pow, hP]; field_simp
      _ ≤ N := mul_le_of_le_one_left hn.le ((div_le_one hh₀).mpr (hρ'.trans hh))
      _ ≤ N^2 := by nlinarith
  · calc
      q = (ρ * h ^ 2 / N) / 2 := by unfold q; ring
      _ ≤ _ := half_le_self (by positivity)
  · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    calc
      (P * ρ)^2 = ρ * (h ^ 3 / N) := by rw [mul_pow, hP]; field_simp
      _ ≤ h ^ 3 / N := mul_le_of_le_one_left (by positivity) hρ'
      _ ≤ (N ^ (3 / 7 - τ)) ^ 3 / N := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hh₀.le hh' 3) hn.le
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le,
          ← Real.rpow_sub_one hn.ne']
        exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)

/-- §9 的短组管。曲率下界由三点面积估计推出。 -/
theorem c3_tube {f : ℝ → ℝ} {N τ : ℝ} {L : ℕ} (hN : 1 ≤ N) (hf : Regular 3 1 f)
    (hL : 3 ≤ L) (hτ : 0 < τ) {i : Index (hits f N) L}
    (hi : i ∈ short (hits f N) L (N ^ (3 / 7 - τ))) :
    let t := param (hits f N) L N i
    let h := Groups.span (hits f N) L i
    let ρ := jet 2 f t
    ∃ T : Tube, T.σ = jet 1 f t ∧ T.ContainsGroup 1 i ∧
      T.q * T.P ≤ 1 * N ^ (-(7 * τ / 2)) ∧ T.h / T.P ≤ 1 * N ∧
      T.q ≤ ρ * h ^ 2 / N ∧ T.γ = 0 ∧ T.P ≤ h ∧ T.P * ρ ≤ N ^ (1 / 7 : ℝ) := by
  intro t h ρ
  have hn := zero_lt_one.trans_le hN
  have hs := Real.sqrt_pos_of_pos hn
  have ht : t ∈ unitSeg := param_mem hn i
  have hh : 1 ≤ h := span_ge_one (by omega) i
  have hh₀ := zero_lt_one.trans_le hh
  have hh' : h ≤ N ^ (3 / 7 - τ) := (Finset.mem_filter.mp hi).2
  have hH : N ^ (3 / 7 - τ) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hc : 1 / Real.sqrt N < ρ := short_curvature hn hL hH hf hi
  have hρ := (one_div_pos.mpr hs).trans hc
  have hρ' : ρ ≤ 1 := (le_abs_self _).trans (hf.2.2 2 (by decide) t ht)
  have hcurv : h ≤ ρ * N := by
    calc
      _ ≤ Real.sqrt N := hh'.trans hH
      _ = 1 / Real.sqrt N * (Real.sqrt N) ^ 2 := by field_simp
      _ = 1 / Real.sqrt N * N := by rw [Real.sq_sqrt hn.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc.le hn.le
  let P := Real.sqrt (h ^ 3 / (ρ * N))
  have hP : P ^ 2 = h ^ 3 / (ρ * N) := Real.sq_sqrt (by positivity)
  obtain ⟨hle, hqP, hhP, hq, hp⟩ := c3_scales hN hτ hh hh' hρ hρ' hcurv hP
  let T : Tube := {
    X₀ := start (hits f N) L i
    Y₀ := N * f t
    σ := jet 1 f t
    γ := 0
    h := h
    q := ρ / (2 * N) * h ^ 2
    P := P
    q_pos := by positivity
    P_pos := Real.sqrt_pos_of_pos (by positivity)
    P_le := hle }
  refine ⟨T, rfl, ?_, hqP, hhP, hq, rfl, hle, hp⟩
  intro k y hy
  let X : ℝ := point (hits f N) L i k
  let X₀ : ℝ := start (hits f N) L i
  have hX : X₀ ≤ X := Nat.cast_le.mpr
    ((point_strictMono i).monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val)))
  have hX' : X ≤ (finish (hits f N) L i : ℝ) := Nat.cast_le.mpr
    ((point_strictMono i).monotone (Fin.mk_le_mk.mpr (show k.val ≤ L - 1 by omega)))
  have hx : X - X₀ ≤ h := sub_le_sub hX' le_rfl
  have hu : T.u X (y : ℝ) = X - X₀ := by
    change X - X₀ + 0 * T.v X (y : ℝ) = _
    rw [zero_mul, add_zero]
  have ha : T.q / T.h ^ 2 = ρ / (2 * N) :=
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hh₀.ne')
  unfold Tube.Contains
  rw [Int.cast_natCast, hu, abs_of_nonneg (sub_nonneg.mpr hX), one_mul, ha]
  refine ⟨hx, ?_⟩
  rw [← hy]
  refine (c3_taylor hf hn ht (hit_mem_unitSeg hn (point_mem i k)) hX hx).trans ?_
  calc
    _ ≤ h ^ 3 / (2 * N ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    _ = ρ / (2 * N) * P ^ 2 := by rw [hP]; field_simp

end ConvexGraph
