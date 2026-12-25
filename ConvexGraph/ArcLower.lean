import ConvexGraph.ArcLengths
import ConvexGraph.ArcCount
import ConvexGraph.ArcLog

/-!
# §8.3. 在无穷多个平方尺度上的格点下界

用 L = 3 d 16ᵐ 同时清除前 m 条弧的宽度和纵向系数的分母。
将曲线纵坐标除以 d 后，依次应用有限格点下界和对数尺度估计。
-/

noncomputable section

namespace ConvexGraph.Endpoint

private theorem scale_width (d : ℕ) {i m : ℕ} (hi : i < m) :
    ∃ n : ℕ, 3 * d * (16:ℝ)^m * width i = 4 * n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    ((depth_le i).trans (Nat.mul_le_mul_left 4 hi))
  refine ⟨d * 2^k, ?_⟩
  rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, hk, pow_add, pow_add, width]
  push_cast
  field_simp
  ring

private theorem scale_slope {d : ℕ} (hd : 0 < d) {i m : ℕ} (hi : i < m) :
    ∃ n : ℤ, 3 * d * (16:ℝ)^m * (((16:ℝ)^(i+1))⁻¹ / d) = (n : ℝ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ m from hi)
  refine ⟨3 * 16^k, ?_⟩
  rw [hk, pow_add]
  push_cast
  field_simp

private theorem widths_lower (m : ℕ) :
    (m:ℝ) / (3 * Real.sqrt (m+4) * ((Nat.log 4 (m+4):ℝ) + 1)) ≤
      ∑ i ∈ Finset.range m, width i := by
  rw [div_eq_mul_inv]
  calc
    _ ≤ (m : ℝ) * width m :=
      mul_le_mul_of_nonneg_left
        ((inv_le_comm₀ (by positivity) (width_pos m)).mpr (width_inv_le m)) (by positivity)
    _ = ∑ _ ∈ Finset.range m, width m := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun _ hi => width_antitone (Finset.mem_range.mp hi).le)

/-- 对每个固定正整数 d，归一化曲线 g/d 在无穷多个平方尺度 N 上有
至少 c √(N log N) / log log N 个格点。 -/
theorem arc_lower (g : ℝ → ℝ) (x y : ℕ → ℝ) (hx : x 0 = 0) (hy : y 0 = 0)
    (hxs : ∀ i, x (i+1) = x i + 3*(width i)^2)
    (hys : ∀ i, y (i+1) = y i - ((16:ℝ)^(i+1))⁻¹ * width i)
    (hend : ∀ i, x i ≤ 1)
    (hg : ∀ i, ∀ t : ℝ, width i / 4 ≤ t → t ≤ 3 * width i / 4 →
      g (x i + arcX (width i) t) = y i - ((16:ℝ)^(i+1))⁻¹ * t)
    (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ l : ℕ, n < l ^ 2 ∧
      let N := (l : ℝ)^2
      1 < Real.log N ∧ c * Real.sqrt (N * Real.log N) / Real.log (Real.log N) ≤
        (count (fun z => g z / d) N : ℝ) := by
  obtain ⟨c, hc, m₀, hscale⟩ := arc_log_bound d hd
  refine ⟨c, hc, ?_⟩
  intro n
  let m := max n m₀
  refine ⟨3 * d * 16^m, ?_, ?_⟩
  · calc
      n ≤ m := le_max_left _ _
      _ < 16^m := Nat.lt_pow_self (by decide)
      _ ≤ 3 * d * 16^m := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ _ := Nat.le_self_pow (by decide) _
  dsimp only
  push_cast
  obtain ⟨hlog, hbound⟩ := hscale m (le_max_right _ _)
  refine ⟨hlog, hbound.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (widths_lower m) (by positivity)).trans ?_
  refine count_arcs x (fun i => y i / d) width (fun i => ((16:ℝ)^(i+1))⁻¹ / d)
    (by positivity) hx (by simp [hy]) (fun i _ => width_pos i) (fun i _ => hxs i)
    ?_ (hend m) (fun _ hi => scale_width d hi) (fun _ hi => scale_slope hd hi) ?_
  · intro i _
    rw [hys i, sub_div, div_mul_eq_mul_div]
  · intro i _ t h₁ h₂
    rw [hg i t h₁ h₂, sub_div, div_mul_eq_mul_div]

end ConvexGraph.Endpoint
