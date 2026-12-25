import ConvexGraph.Basic
import Mathlib.Data.Nat.Log

/-!
# §8.3. 从弧段数 m 换到格点尺度 N

取 L = 3 d 16ᵐ 和 N = L²。只需 m ≥ max(4, 3d)，便有
m + 4 ≤ log N ≤ 32 m，而四进制整对数加一至多为 2 log log N。
-/

noncomputable section

namespace ConvexGraph.Endpoint

private theorem log_four_ge_one : 1 ≤ Real.log 4 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num at h ⊢
  linarith

private theorem arc_scale_log {d m : ℕ} (hd : 0 < d) (hm : max 4 (3*d) ≤ m) :
    let N := (3 * d * (16:ℝ)^m)^2
    (m:ℝ) + 4 ≤ Real.log N ∧ Real.log N ≤ 32 * m := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast (max_le_iff.mp hm).1
  have hdm : (3 : ℝ) * d ≤ m := by exact_mod_cast (max_le_iff.mp hm).2
  have h16 : 2 ≤ Real.log 16 := by
    rw [show (16 : ℝ) = 4^2 by norm_num, Real.log_pow]
    norm_num
    linarith [log_four_ge_one]
  have h16' : Real.log 16 ≤ 16 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hlo : 0 ≤ Real.log (3*d) := Real.log_nonneg (by linarith)
  have hhi : Real.log (3*d) ≤ 3*d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  dsimp only
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num
  constructor
  · linarith [mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg (α := ℝ) m)]
  · linarith [mul_le_mul_of_nonneg_left h16' (Nat.cast_nonneg (α := ℝ) m)]

private theorem arc_log_level (m : ℕ) {z : ℝ} (hz : (m:ℝ) + 4 ≤ z) :
    (Nat.log 4 (m+4) : ℝ) + 1 ≤ 2 * Real.log z := by
  have hp : (4:ℝ) ^ Nat.log 4 (m+4) ≤ m + 4 := by
    exact_mod_cast Nat.pow_log_le_self 4 (by omega : m+4 ≠ 0)
  have h₁ := Real.log_le_log (by positivity) (hp.trans hz)
  rw [Real.log_pow] at h₁
  have h₂ : (Nat.log 4 (m+4) : ℝ) ≤ Real.log z :=
    (le_mul_of_one_le_right (by positivity) log_four_ge_one).trans h₁
  have h₃ : 1 ≤ Real.log z :=
    log_four_ge_one.trans (Real.log_le_log (by norm_num) (by linarith))
  linarith

/-- §8.3 的尺度转换。常数可以统一取 1/96，门槛依赖于 d。 -/
theorem arc_log_bound (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let L : ℝ := 3 * d * (16:ℝ)^m
      let N := L^2
      1 < Real.log N ∧ c * Real.sqrt (N * Real.log N) / Real.log (Real.log N) ≤
        L/2 * ((m:ℝ) / (3 * Real.sqrt (m+4) * ((Nat.log 4 (m+4):ℝ) + 1))) := by
  refine ⟨1/96, by norm_num, max 4 (3*d), ?_⟩
  intro m hm L N
  have hL : 0 < L := by unfold L; positivity
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast (max_le_iff.mp hm).1
  obtain ⟨hlo, hhi⟩ : (m:ℝ) + 4 ≤ Real.log N ∧ Real.log N ≤ 32 * m :=
    arc_scale_log hd hm
  have hN : 1 < Real.log N := by linarith
  have hlog := Real.log_pos hN
  have hs : Real.sqrt (Real.log N) * Real.sqrt (m+4) ≤ 8*m := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ Real.log N), Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ 32 * (m:ℝ) * (2*m) :=
        mul_le_mul hhi (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hp := mul_le_mul hs (arc_log_level m hlo) (by positivity) (by positivity)
  refine ⟨hN, ?_⟩
  rw [Real.sqrt_mul (by unfold N; positivity : 0 ≤ N),
    show Real.sqrt N = L from Real.sqrt_sq hL.le]
  field_simp
  linarith only [hp, mul_le_mul_of_nonneg_left hp hL.le]

end ConvexGraph.Endpoint
