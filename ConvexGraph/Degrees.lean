import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# §4 · 次数差分与统一选参

取 j = D + d。对每个 e ≤ D，j-e 至少为 d。
因此只需一次选取 d > D 且 ηd > 4D，即可同时控制所有次数的奇数项损失。
-/

namespace ConvexGraph.Packing

/-- 次数至多 d 的二元多项式空间的维数。 -/
def dim (d : ℕ) : ℕ := (d + 1) * (d + 2) / 2

/-- 任一变量在普通基中的总指数。 -/
def wt (d : ℕ) : ℕ := (d + 2).choose 3

/-- 第一指数为奇数的适配基向量个数。 -/
def oddCount (d : ℕ) : ℕ := (d + 1) ^ 2 / 4

theorem dim_eq_choose (d : ℕ) : dim d = (d + 2).choose 2 := by
  rw [Nat.choose_two_right, dim, mul_comm]
  rfl

theorem dim_mono : Monotone dim := by
  intro a b hab
  rw [dim_eq_choose, dim_eq_choose]
  exact Nat.choose_le_choose 2 (by omega)

theorem dim_pos (d : ℕ) : 0 < dim d := by
  rw [dim_eq_choose]
  exact Nat.choose_pos (by omega)

theorem two_mul_dim (d : ℕ) : 2 * dim d = (d + 1) * (d + 2) := by
  rw [dim_eq_choose, mul_comm, ← Nat.add_one_mul_choose_eq (d + 1) 1, Nat.choose_one_right]
  exact Nat.mul_comm _ _

theorem wt_succ (d : ℕ) : wt (d + 1) = dim d + wt d := by
  rw [wt, wt, dim_eq_choose]
  exact Nat.choose_succ_succ (d + 2) 2

theorem wt_gap (e d : ℕ) : e * dim d + wt d ≤ wt (e + d) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.succ_add, wt_succ, Nat.succ_mul, add_right_comm, add_comm _ (dim d)]
    exact Nat.add_le_add (dim_mono (Nat.le_add_left _ _)) ih

theorem odd_gap (e d : ℕ) : oddCount (e + d) ≤ e * (e + d + 1) + oddCount d := by
  unfold oddCount
  have h : (e + d + 1) ^ 2 ≤ 4 * (e * (e + d + 1)) + (d + 1) ^ 2 := by
    nlinarith
  omega

/-- 引理 4.1 的次数 j 一次选定，对所有 0 ≤ e ≤ D 有效。 -/
theorem exists_degree (D : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ j : ℕ, D < j ∧ ∀ e ≤ D, (↑(e * (j + 1)) : ℝ) ≤ η * (dim (j - e) : ℝ) := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max (D : ℝ) (4 * D / η))
  obtain ⟨hdD, hdη⟩ := max_lt_iff.mp hd
  have hDd : D < d := by exact_mod_cast hdD
  have hdη' : 4 * (D : ℝ) ≤ η * (d + 2) := by
    linarith only [(div_lt_iff₀ hη).mp hdη, hη]
  have hdim : 2 * (dim d : ℝ) = ((d : ℝ) + 1) * (d + 2) := by
    exact_mod_cast two_mul_dim d
  refine ⟨D + d, by omega, ?_⟩
  intro e he
  calc
    (↑(e * (D + d + 1)) : ℝ) ≤ (D : ℝ) * (2 * (d + 1)) := by
      exact_mod_cast Nat.mul_le_mul he (by omega : D + d + 1 ≤ 2 * (d + 1))
    _ ≤ η * (dim d : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_right hdη' (by positivity : 0 ≤ (d : ℝ) + 1),
        congrArg (fun x : ℝ => η * x) hdim]
    _ ≤ η * (dim (D + d - e) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (dim_mono (by omega))) hη.le

end ConvexGraph.Packing
