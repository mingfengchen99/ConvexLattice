import ConvexGraph.Volume

/-!
# §3.3 · 小体积阈值

先令 4τD > 3，得到 4τ wt D > oddCount D。再一次性吸收常数，
因此尺度阈值只依赖于 τ 与 b。
-/

namespace ConvexGraph.Packing

theorem three_mul_wt (D : ℕ) : 3 * wt D = D * dim D := by
  rw [wt, dim_eq_choose, mul_comm 3, ← Nat.add_one_mul_choose_eq (D + 1) 2,
    mul_comm, Nat.choose_mul_succ_eq (D + 1) 2, mul_comm D]
  rfl

theorem oddCount_le_dim (D : ℕ) : oddCount D ≤ dim D := by
  have h : (D + 1) ^ 2 ≤ (D + 1) * (D + 2) := by nlinarith
  unfold oddCount
  have := two_mul_dim D
  omega

private theorem threshold {A α N : ℝ} (hA : 0 ≤ A) (hα : 0 < α)
    (hN : A ^ α⁻¹ ≤ N) : A ≤ N ^ α := by
  have := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hN hα.le
  rwa [Real.rpow_inv_rpow hA hα.ne'] at this

theorem small_volume_eventually {τ b : ℝ} (hτ : 0 < τ) (hb : 1 ≤ b) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ N₀ : ℝ, ∀ N ≥ N₀, ∀ u v : ℝ,
      0 < u → u ≤ b * N ^ (-(4 * τ)) → 0 < v → v ≤ b * N →
      u ≤ 1 ∧ (Nat.factorial (dim D) : ℝ) * ((b^2+1)^D)^dim D * volumeFactor D u v < 1 := by
  have hτ' : 0 < 4 * τ := by positivity
  obtain ⟨D, hD⟩ := exists_nat_gt (max 1 (3 / (4 * τ)))
  obtain ⟨hD₁, hD₂⟩ := max_lt_iff.mp hD
  have hD₁' : 1 < D := by exact_mod_cast hD₁
  have hd : 0 < (dim D : ℝ) := by exact_mod_cast dim_pos D
  have hw : 3 * (wt D : ℝ) = D * (dim D : ℝ) := by exact_mod_cast three_mul_wt D
  let δ : ℝ := 4 * τ * (wt D : ℝ) - oddCount D
  have hδ : 0 < δ := by
    have ho : (oddCount D : ℝ) ≤ dim D := by exact_mod_cast oddCount_le_dim D
    unfold δ
    linarith only [ho, mul_lt_mul_of_pos_right ((div_lt_iff₀ hτ').mp hD₂) hd,
      congrArg (fun x : ℝ => τ * x) hw]
  let K := (Nat.factorial (dim D) : ℝ) * ((b^2+1)^D)^dim D
  let A := K * b ^ wt D * b ^ oddCount D
  have hb₀ := zero_lt_one.trans_le hb
  have hK : 0 ≤ K := by unfold K; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨D, hD₁', max 1 (max (b ^ (4 * τ)⁻¹) ((A + 1) ^ δ⁻¹)), ?_⟩
  intro N hN u v hu hu' hv hv'
  obtain ⟨hn, h₁, h₂⟩ := (show 1 ≤ N ∧ _ ∧ _ by simpa only [max_le_iff] using hN)
  have hn₀ := zero_lt_one.trans_le hn
  constructor
  · refine hu'.trans ?_
    rw [Real.rpow_neg hn₀.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact threshold hb₀.le hτ' h₁
  have hAN : A < N ^ δ := lt_of_lt_of_le (lt_add_one A)
    (threshold (by positivity : 0 ≤ A + 1) hδ h₂)
  calc
    K * volumeFactor D u v ≤ K * ((b * N ^ (-(4 * τ))) ^ wt D * (b * N) ^ oddCount D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hu.le hu' _)
        (pow_le_pow_left₀ hv.le hv' _) (by positivity) (by positivity)) hK
    _ = A * N ^ (-δ) := by
      have he : -δ = -(4 * τ) * (wt D : ℝ) + oddCount D := by unfold δ; ring
      rw [he, Real.rpow_add hn₀, Real.rpow_mul_natCast hn₀.le, Real.rpow_natCast,
        mul_pow, mul_pow]
      unfold A
      ring
    _ < 1 := by rwa [Real.rpow_neg hn₀.le, ← div_eq_mul_inv, div_lt_one (by positivity)]

end ConvexGraph.Packing
