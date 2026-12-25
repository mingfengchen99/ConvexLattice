import ConvexGraph.LeadingValue
import ConvexGraph.Planar

/-!
# §5.1. 沿整数方向提取最高次齐次式

把两个展开式在 (X₀ + r/t, Y₀ + s/t) 处的等式乘以 t^e。
两边逐项消去分母，连续延拓到 t = 0，即得到最高次部分的等式。
-/

noncomputable section

open ConvexGraph.Adapted

namespace ConvexGraph.Packing

variable {e : ℕ}

private theorem rescale_pow {t : ℝ} (ht : t ≠ 0) {n : ℕ} (hn : n ≤ e) (x : ℝ) :
    t^e * (x / t^n) = t^(e-n) * x := by
  rw [← mul_div_assoc, div_eq_iff (pow_ne_zero n ht)]
  calc
    _ = t^(e-n+n) * x := by rw [Nat.sub_add_cancel hn]
    _ = _ := by rw [pow_add]; ring

private theorem rescale_mon {t : ℝ} (ht : t ≠ 0) (X Y : ℝ) (i : Idx e) :
    t^e * mon e (X/t) (Y/t) i = t^(e-(i.val.1+i.val.2)) * mon e X Y i := by
  rw [mon, div_pow, div_pow, div_mul_div_comm, ← pow_add, rescale_pow ht i.property]
  rfl

private theorem rescale_adapted {t : ℝ} (ht : t ≠ 0) (U V z : ℝ) (i : Idx e) :
    t^e * adapted e (U/t) (V/t) (z/t^2) i =
      t^(e-(i.val.1+i.val.2)) * adapted e U V z i := by
  rw [adapted, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
    ← pow_mul, ← pow_add, ← pow_add, Nat.div_add_mod, rescale_pow ht i.property]
  rfl

private def homSum (t : ℝ) (v c : Idx e → ℝ) : ℝ :=
  ∑ i, t ^ (e - (i.val.1 + i.val.2)) * v i * c i

private theorem homSum_zero (v c : Idx e → ℝ) :
    homSum 0 v c = ∑ i, if i.val.1 + i.val.2 = e then v i * c i else 0 := by
  unfold homSum
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val.1 + i.val.2 = e
  · simp [h]
  · have hn := i.property
    rw [if_neg h, zero_pow (by omega), zero_mul, zero_mul]

namespace Tube

variable (T : Tube)

/-- 剪切后的方向坐标。 -/
def dirV (r s : ℤ) := (s : ℝ) - (r : ℝ) * T.σ
def dirU (r s : ℤ) := (r : ℝ) + T.γ * T.dirV r s

private theorem scaled_coords (r s : ℤ) {t : ℝ} (ht : t ≠ 0) :
    let x := (t * T.X₀ + r) / t
    let y := (t * T.Y₀ + s) / t
    let a := T.dirU r s / T.h
    let b := T.dirV r s / T.q
    T.U x y = a / t ∧ T.V x y = b / t ∧ T.z x y = ((t*b-a^2)/T.δ) / t^2 := by
  intro x y a b
  have hx : x - T.X₀ = r / t := by unfold x; field_simp; ring
  have hy : y - T.Y₀ = s / t := by unfold y; field_simp; ring
  have hv : T.v x y = T.dirV r s / t := by
    rw [v, hx, hy, dirV]
    ring
  have hu : T.u x y = T.dirU r s / t := by
    rw [u, hx, hv, dirU]
    ring
  have hU : T.U x y = a / t := by rw [U, hu, div_right_comm]
  have hV : T.V x y = b / t := by rw [V, hv, div_right_comm]
  refine ⟨hU, hV, ?_⟩
  rw [z, hU, hV]
  have := T.delta_pos
  field_simp

private theorem homSum_eq {φ : Idx e → ℤ} {c : Idx e → ℝ} (hc : T.Expands φ c)
    (r s : ℤ) (t : ℝ) :
    homSum t (mon e (t*T.X₀+r) (t*T.Y₀+s)) ((Int.castRingHom ℝ) ∘ φ) =
    homSum t (adapted e (T.dirU r s / T.h) (T.dirV r s / T.q)
      ((t * (T.dirV r s / T.q) - (T.dirU r s / T.h)^2) / T.δ)) c := by
  let a := T.dirU r s / T.h
  let b := T.dirV r s / T.q
  let f := fun t : ℝ => homSum t (mon e (t*T.X₀+r) (t*T.Y₀+s)) ((Int.castRingHom ℝ) ∘ φ)
  let g := fun t : ℝ => homSum t (adapted e a b ((t*b-a^2)/T.δ)) c
  have hf : Continuous f := by
    unfold f homSum mon
    apply continuous_finsetSum
    intro i _
    fun_prop
  have hg : Continuous g := by
    unfold g homSum adapted
    apply continuous_finsetSum
    intro i _
    fun_prop
  suffices f = g from congrFun this t
  apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hf hg
  intro w hw
  change w ≠ 0 at hw
  have he := hc ((w*T.X₀+r)/w) ((w*T.Y₀+s)/w)
  obtain ⟨hU, hV, hz⟩ := T.scaled_coords r s hw
  rw [hU, hV, hz] at he
  have h := congrArg (fun x => w ^ e * x) he.symm
  simp only [dotProduct, Finset.mul_sum, ← mul_assoc, rescale_mon hw, rescale_adapted hw] at h
  exact h

/-- §5 的最高次项公式。归一化误差 z 对应的二次部分是 −(u/P)²。 -/
theorem leading_identity {φ : Idx e → ℤ} {c : Idx e → ℝ} (hc : T.Expands φ c)
    (r s : ℤ) :
    (leadingValue φ r s : ℝ) =
      ∑ i : Idx e, if i.val.1 + i.val.2 = e then
        adapted e (T.dirU r s / T.h) (T.dirV r s / T.q)
          (-(T.dirU r s / T.P)^2) i * c i else 0 := by
  have he : (leadingValue φ r s : ℝ) =
      homSum 0 (mon e (0*T.X₀+r) (0*T.Y₀+s)) ((Int.castRingHom ℝ) ∘ φ) := by
    rw [homSum_zero, leadingValue, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val.1 + i.val.2 = e
    · simp [h, mon]
      ring
    simp [h]
  rw [he, T.homSum_eq hc r s 0, homSum_zero]
  have hδ : (0 * (T.dirV r s / T.q) - (T.dirU r s / T.h)^2) / T.δ =
      -(T.dirU r s / T.P)^2 := by
    rw [zero_mul, zero_sub, δ, neg_div, ← div_pow, div_div_div_cancel_right₀ T.h_pos.ne']
  rw [hδ]

theorem dirU_bound (r s : ℤ) :
    |T.dirU r s / T.P| ≤ T.size r s / (T.q*T.P) := by
  have hb : |T.q * T.dirU r s| ≤ T.size r s := le_max_left _ _
  rw [abs_mul, abs_of_pos T.q_pos] at hb
  rw [abs_div, abs_of_pos T.P_pos, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ T.q_pos).mpr (by rwa [mul_comm])) T.P_pos.le

theorem dirV_bound (r s : ℤ) :
    |T.dirV r s / T.q| ≤ T.size r s / (T.q*T.P) := by
  have hb : |T.P * T.dirV r s| ≤ T.size r s := le_max_right _ _
  rw [abs_mul, abs_of_pos T.P_pos] at hb
  rw [abs_div, abs_of_pos T.q_pos, mul_comm T.q, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ T.P_pos).mpr (by rwa [mul_comm])) T.q_pos.le

theorem leading_term_bound (r s : ℤ) (i : Idx e) (hi : i.val.1 + i.val.2 = e) :
    |adapted e (T.dirU r s / T.h) (T.dirV r s / T.q) (-(T.dirU r s / T.P)^2) i| ≤
      (T.size r s / (T.q*T.P))^e := by
  let L := T.size r s / (T.q*T.P)
  have hL : 0 ≤ L := div_nonneg (T.size_nonneg r s) (mul_pos T.q_pos T.P_pos).le
  have hu : |T.dirU r s / T.h| ≤ L := by
    refine le_trans ?_ (T.dirU_bound r s)
    rw [abs_div, abs_div, abs_of_pos T.P_pos, abs_of_pos T.h_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) T.P_pos T.P_le
  rw [adapted, abs_mul, abs_mul, abs_pow, abs_neg, abs_pow, abs_pow, abs_pow]
  calc
    _ ≤ (L^2)^(i.val.1 / 2) * L^(i.val.1 % 2) * L^i.val.2 :=
      mul_le_mul
        (mul_le_mul
          (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) (T.dirU_bound r s) 2) _)
          (pow_le_pow_left₀ (abs_nonneg _) hu _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) (T.dirV_bound r s) _) (by positivity) (by positivity)
    _ = L^e := by rw [← pow_mul, ← pow_add, ← pow_add, Nat.div_add_mod, hi]

end Tube

/-- §5.1. 用适配系数的最大绝对值和剪切方向的加权上确界估计最高次齐次式。 -/
theorem leading_bound (T : Tube) {e : ℕ} {φ : Idx e → ℤ} {c : Idx e → ℝ}
    (hc : T.Expands φ c) (r s : ℤ) :
    |(leadingValue φ r s : ℝ)| ≤ (dim e : ℝ) * ‖c‖ * (T.size r s / (T.q*T.P))^e := by
  rw [T.leading_identity hc]
  have hL := div_nonneg (T.size_nonneg r s) (mul_pos T.q_pos T.P_pos).le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ (‖c‖ * (T.size r s / (T.q*T.P))^e) ?_).trans_eq ?_
  · intro i _
    by_cases hi : i.val.1 + i.val.2 = e
    · rw [if_pos hi, abs_mul, mul_comm]
      have hci : |c i| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c i
      exact mul_le_mul hci (T.leading_term_bound r s i hi) (abs_nonneg _) (norm_nonneg _)
    rw [if_neg hi, abs_zero]
    positivity
  rw [Finset.card_univ, card_idx_dim, nsmul_eq_mul, mul_assoc]

end ConvexGraph.Packing
