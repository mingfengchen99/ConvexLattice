import ConvexGraph.Basic

/-!
# §§5, 9. Orienting a lattice direction

An error below one excludes a nonzero vertical integer vector. Simultaneous
negation of both coordinates then makes the denominator positive.
-/

namespace ConvexGraph

theorem positive_direction {σ A R : ℝ} {r s : ℤ} (hne : r ≠ 0 ∨ s ≠ 0)
    (hR : |(r : ℝ)| ≤ R) (hA : |(s : ℝ) - (r : ℝ) * σ| ≤ A) (ha : A < 1) :
    ∃ r' s' : ℤ, 1 ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ R ∧
      |(s' : ℝ) - (r' : ℝ) * σ| ≤ A := by
  have hr : r ≠ 0 := by
    intro hz
    have hs : (1 : ℝ) ≤ |(s : ℝ)| := by
      exact_mod_cast Int.one_le_abs (hne.resolve_left (not_not.mpr hz))
    rw [hz, Int.cast_zero, zero_mul, sub_zero] at hA
    exact ha.not_ge (hs.trans hA)
  have h : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
  rcases le_total 0 (r : ℝ) with hp | hn
  · rw [abs_of_nonneg hp] at h hR
    exact ⟨r, s, h, hR, hA⟩
  · rw [abs_of_nonpos hn] at h hR
    refine ⟨-r, -s, ?_⟩
    rw [Int.cast_neg, Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]
    exact ⟨h, hR, hA⟩

end ConvexGraph
