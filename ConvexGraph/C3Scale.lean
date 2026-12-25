import ConvexGraph.CountingScales

/-!
# §9. Numerical estimates for the C³ scales

With H = N^(3/7-τ) and M = C N^η, the product controlling the
rational count is at most 8M² H² N^(1/7)/N. The term N^(1/7)
is retained throughout the count.
-/

namespace ConvexGraph.Counting

variable {N τ η C : ℝ}

theorem c3_scales (hN : 1 ≤ N) (hη : 0 < η) (hτ : 2*η < τ) (hC : 1 ≤ C)
    (hbig : (8*C^2) ^ (τ - 2*η)⁻¹ ≤ N) :
    let H := N ^ (3 / 7 - τ)
    let M := C * N^η
    H ≤ Real.sqrt N / 2 ∧ 1 ≤ M ∧ M * H ≤ N ∧
    8 * M ^ 2 * H ^ 2 * N ^ (1 / 7 : ℝ) / N ≤ 1 ∧ M * H^2 / N < 1 := by
  intro H M
  have hn := zero_lt_one.trans_le hN
  have ht := sub_pos.mpr hτ
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hN hη.le)
  have hp := zero_lt_one.trans_le hm
  have h8 : 8 * M ^ 2 ≤ N ^ τ := by
    have hc : 8 * C ^ 2 ≤ N ^ (τ - 2*η) := by
      have hc₀ : 0 ≤ 8 * C ^ 2 := by positivity
      have := Real.rpow_le_rpow (Real.rpow_nonneg hc₀ _) hbig ht.le
      rwa [Real.rpow_inv_rpow hc₀ ht.ne'] at this
    calc
      _ = 8 * C ^ 2 * N ^ (2*η) := by
        unfold M
        rw [mul_pow, mul_comm 2 η, ← Real.rpow_mul_natCast hn.le]
        norm_num
        ring
      _ ≤ N ^ (τ - 2*η) * N ^ (2*η) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [← Real.rpow_add hn, sub_add_cancel]
  have h2 : 2 ≤ N ^ τ := by nlinarith
  have hM : M ≤ N ^ τ := by nlinarith
  have hH : 0 < H := Real.rpow_pos_of_pos hn _
  have hprod : N ^ τ * H = N ^ (3/7 : ℝ) := by
    unfold H
    rw [← Real.rpow_add hn, add_sub_cancel]
  have hsmall : 8 * M ^ 2 * H ^ 2 * N ^ (1/7 : ℝ) / N ≤ 1 := by
    rw [div_le_one hn]
    calc
      _ ≤ (N ^ τ) ^ 2 * H ^ 2 * N ^ (1/7 : ℝ) := by
        have hle : 8 * M ^ 2 ≤ (N ^ τ) ^ 2 := h8.trans (by nlinarith)
        gcongr
      _ = N := by
        rw [← mul_pow, hprod, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
        norm_num
  refine ⟨?_,hm,?_,hsmall,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, Real.sqrt_eq_rpow]
    exact ((mul_le_mul_of_nonneg_right h2 hH.le).trans_eq hprod).trans
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
  · exact ((mul_le_mul_of_nonneg_right hM hH.le).trans_eq hprod).trans
      (Real.rpow_le_self_of_one_le hN (by norm_num))
  · have h1 : 1 ≤ N ^ (1/7 : ℝ) := Real.one_le_rpow hN (by norm_num)
    rw [div_le_one hn] at hsmall
    rw [div_lt_one hn]
    have hlt : M < 8 * M^2 := by nlinarith
    exact (mul_lt_mul_of_pos_right hlt (pow_pos hH 2)).trans_le
      ((le_mul_of_one_le_right (by positivity) h1).trans hsmall)

/-- The extra N^(1/7) in the group count combines with H = N^(3/7-τ).
All three logarithms are absorbed by the available margin τ - 2η. -/
theorem c3_sum (hN : 1 ≤ N) (hη : 0 < η) (hτ : 2*η < τ) (hC : 1 ≤ C) :
    let H := N ^ (3 / 7 - τ)
    let M := C * N^η
    logLoss N ^ 3 * (1768 * M ^ 2 * N ^ (1 / 7 : ℝ) * H) + N/H + 1 ≤
      (1768 * C^2 * logConstant (τ - 2*η) + 2) * N ^ (4/7 + τ) := by
  intro H M
  have hn := zero_lt_one.trans_le hN
  have ht := sub_pos.mpr hτ
  have hτ' : 0 < τ := by linarith
  have h0 := zero_lt_one.trans_le hC
  have hlog := logConstant_pos ht
  have hH : 0 < H := Real.rpow_pos_of_pos hn _
  have he : N / H = N ^ (4 / 7 + τ) := by
    rw [show (4 / 7 + τ) = 1 - (3 / 7 - τ) by ring, Real.rpow_sub hn, Real.rpow_one]
  have hprod : N ^ (τ - 2*η) * (N ^ η)^2 * N ^ (1/7 : ℝ) * H = N ^ (4/7 : ℝ) := by
    unfold H
    rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn, ← Real.rpow_add hn,
      ← Real.rpow_add hn]
    congr 1
    push_cast
    ring
  have hs : logLoss N ^ 3 * (1768 * M ^ 2 * N ^ (1/7 : ℝ) * H) ≤
      1768 * C^2 * logConstant (τ - 2*η) * N ^ (4/7 + τ) := by
    calc
      _ ≤ (logConstant (τ - 2*η) * N ^ (τ - 2*η)) *
          (1768 * M ^ 2 * N ^ (1/7 : ℝ) * H) :=
        mul_le_mul_of_nonneg_right (logLoss_cube_le hN ht) (by positivity)
      _ = 1768 * C^2 * logConstant (τ - 2*η) *
          (N ^ (τ - 2*η) * (N ^ η)^2 * N ^ (1/7 : ℝ) * H) := by unfold M; ring
      _ ≤ _ := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN (le_add_of_nonneg_right hτ'.le)) (by positivity)
  have h1 : 1 ≤ N ^ (4/7 + τ) := Real.one_le_rpow hN (by positivity)
  rw [he]
  linarith only [hs,h1]

end ConvexGraph.Counting
