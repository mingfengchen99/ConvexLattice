import ConvexGraph.ArcLengths
import ConvexGraph.ArcCount

/-!
# §8. Locally overlapping intervals around the joins

The i-th interval covers the middle of arc i, the join at X(i+1), and
a short piece of arc i+1. On the overlap, both formulas equal the same
unsmoothed parabola. The first interval starts strictly to the left of zero.
-/

noncomputable section

namespace ConvexGraph.Endpoint

open Set Filter Topology

def X (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 3 * (width i)^2
def a (n : ℕ) : ℝ := ((16:ℝ)^(n+1))⁻¹
def Y (n : ℕ) : ℝ := -∑ i ∈ Finset.range n, a i * width i
def ratio (i : ℕ) : ℝ := width (i+1) / width i

theorem a_pos (i : ℕ) : 0 < a i := by unfold a; positivity
theorem X_zero : X 0 = 0 := by simp [X]
theorem Y_zero : Y 0 = 0 := by simp [Y]
theorem X_step (i : ℕ) : X (i+1) = X i + 3 * (width i)^2 := Finset.sum_range_succ _ _
theorem Y_step (i : ℕ) : Y (i+1) = Y i - a i * width i := by
  rw [Y, Finset.sum_range_succ, Y]; ring
theorem a_step (i : ℕ) : a (i+1) = a i / 16 := by
  rw [a, a, pow_succ _ (i+1), mul_inv, div_eq_mul_inv]
theorem ratio_cases (i : ℕ) : ratio i = 1 ∨ ratio i = 1/2 ∨ ratio i = 1/4 := by
  have hw := width_pos i
  unfold ratio
  rcases width_step i with h|h|h
  · left; rw [h, div_self hw.ne']
  · right; left; rw [h]; field_simp
  · right; right; rw [h]; field_simp

theorem X_strict : StrictMono X := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := width_pos i
  rw [X_step]
  exact lt_add_of_pos_right _ (by positivity)

theorem X_limit : Tendsto X atTop (𝓝 1) := length_sum.tendsto_sum_nat
theorem X_lt_one (i : ℕ) : X i < 1 := by
  refine (X_strict (Nat.lt_succ_self i)).trans_le ?_
  exact ge_of_tendsto X_limit (eventually_atTop.2 ⟨i+1, fun _ hj => X_strict.monotone hj⟩)

def margin : ℝ := width 0 ^ 2 / 4
theorem margin_pos : 0 < margin := by have := width_pos 0; unfold margin; positivity

def lower : ℕ → ℝ
  | 0 => -margin
  | i+1 => X (i+1) + width (i+1)^2 / 3

def upper (i : ℕ) := X (i+1) + width (i+1)^2 / 2
def cell (i : ℕ) := Ioo (lower i) (upper i)
def coord (i : ℕ) (z : ℝ) := (z - X (i+1)) / width i ^ 2

theorem lower_le (i : ℕ) : lower i ≤ X i + width i^2 / 3 := by
  cases i with
  | zero => rw [lower, X_zero]; linarith [margin_pos, sq_nonneg (width 0)]
  | succ i => exact le_rfl

theorem upper_lt (i : ℕ) : upper i < X (i+2) := by
  unfold upper
  rw [X_step (i+1)]
  linarith [pow_pos (width_pos (i+1)) 2]

theorem cell_sub {i : ℕ} {t : ℝ} (ht : t ∈ cell i) : t ∈ Ioo (-margin) 1 := by
  refine ⟨lt_of_le_of_lt ?_ ht.1, ht.2.trans ((upper_lt _).trans (X_lt_one _))⟩
  cases i with
  | zero => exact le_rfl
  | succ i =>
    have h := X_strict (Nat.zero_lt_succ i)
    rw [X_zero] at h
    rw [lower]
    linarith [margin_pos, sq_nonneg (width (i+1))]

end ConvexGraph.Endpoint
