import ConvexGraph.Vertical

/-!
# §5. A reduced fraction from a unimodular basis

The determinant identity gives Bézout coefficients. After excluding vertical
directions, a common sign change preserves both coprimality and the slope.
-/

namespace ConvexGraph

theorem reduced_direction {σ A R : ℝ} {r s : ℤ}
    (hunit : ∃ u v : ℤ, |r*v - s*u| = 1)
    (hR : |(r : ℝ)| ≤ R) (hA : |(s : ℝ) - (r : ℝ) * σ| ≤ A) (ha : A < 1) :
    ∃ r' s' : ℤ, 1 ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ R ∧ IsCoprime r' s' ∧
      |σ - (s' : ℝ) / r'| ≤ A / r' := by
  obtain ⟨u, v, huv⟩ := hunit
  have hc : IsCoprime r s := by
    rcases (abs_eq zero_le_one).mp huv with h | h
    · exact ⟨v, -u, by rw [← h]; ring⟩
    · exact ⟨-v, u, by rw [← neg_neg (1 : ℤ), ← h]; ring⟩
  have hr : r ≠ 0 := by
    intro hz
    have hs : s ≠ 0 := by
      intro hs
      simp [hz, hs] at huv
    have h : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
    rw [hz, Int.cast_zero, zero_mul, sub_zero] at hA
    exact ha.not_ge (h.trans hA)
  have he : |σ - (s : ℝ) / r| ≤ A / |(r : ℝ)| := by
    rw [sub_div' (Int.cast_ne_zero.mpr hr), abs_div, mul_comm σ, abs_sub_comm]
    exact div_le_div_of_nonneg_right hA (abs_nonneg _)
  have h : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
  rcases le_total 0 (r : ℝ) with hp | hn
  · rw [abs_of_nonneg hp] at h hR he
    exact ⟨r, s, h, hR, hc, he⟩
  · rw [abs_of_nonpos hn] at h hR he
    refine ⟨-r, -s, ?_⟩
    rw [Int.cast_neg, Int.cast_neg, neg_div_neg_eq]
    exact ⟨h, hR, hc.neg_left.neg_right, he⟩

end ConvexGraph
