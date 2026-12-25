import ConvexGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# §6. Counting short groups at a fixed scale

The slope separation and local oscillation are the analytic inputs. The direction
estimate from §5 supplies the integers. Everything else is finite counting.
Rational values are deduplicated as real numbers, so no coprimality assumption
is needed. The factor involving curvature is retained for §9.
-/

noncomputable section
namespace ConvexGraph.Counting

open Finset
variable {ι β : Type*}

/-- Members of a common unit bin differ by strictly less than one. -/
theorem floor_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) :
    |x - y| < 1 := by
  have x₁ := Nat.floor_le hx
  have x₂ := Nat.lt_floor_add_one x
  rw [h] at x₁ x₂
  exact abs_sub_lt_iff.mpr ⟨by linarith [Nat.floor_le hy], by linarith [Nat.lt_floor_add_one y]⟩

/-- A finite family of real numbers of diameter at most L separated by d. -/
theorem card_le_of_gap (S : Finset ι) (f : ι → ℝ) {L d : ℝ} (hL : 0 ≤ L) (hd : 0 < d)
    (diam : ∀ i ∈ S, ∀ j ∈ S, |f i - f j| ≤ L)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ |f i - f j|) :
    (S.card : ℝ) ≤ 1 + L / d := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image f h
  have hcard : S.card ≤ (range (⌊L / d⌋₊ + 1)).card := by
    apply card_le_card_of_injOn (fun i => ⌊(f i - f m) / d⌋₊)
    · intro i hi
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
        ((le_abs_self _).trans (diam i hi m hm)) hd.le))
    · intro i hi j hj hij
      have hnear := floor_gap (div_nonneg (sub_nonneg.mpr (hmin i hi)) hd.le)
        (div_nonneg (sub_nonneg.mpr (hmin j hj)) hd.le) hij
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hd,
        div_lt_iff₀ hd, one_mul] at hnear
      exact by_contra fun hne => (gap i hi j hj hne).not_gt hnear
  rw [card_range] at hcard
  calc
    (S.card : ℝ) ≤ (⌊L / d⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ 1 + L / d := by linarith [Nat.floor_le (div_nonneg hL hd.le)]

/-- Bound a finite set using a real bound on the sizes of all fibers. -/
theorem card_le_of_fibers [DecidableEq β] (S : Finset ι) (f : ι → β) (T : Finset β)
    {C : ℝ} (maps : ∀ i ∈ S, f i ∈ T)
    (bound : ∀ b ∈ T, ((S.filter (fun i => f i = b)).card : ℝ) ≤ C) :
    (S.card : ℝ) ≤ T.card * C := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := T) (fun i hi => maps i hi), Nat.cast_sum]
  simpa only [nsmul_eq_mul] using T.sum_le_card_nsmul _ C bound

/-- Distinct values with positive denominators at most 2X have spacing at least 1/(4X²). -/
theorem fraction_gap {r s r' s' : ℤ} {X : ℝ}
    (hr : 0 < (r : ℝ)) (hr' : 0 < (r' : ℝ))
    (hX : (r : ℝ) ≤ 2 * X) (hX' : (r' : ℝ) ≤ 2 * X)
    (hne : (s : ℝ) / r ≠ (s' : ℝ) / r') :
    1 / (4 * X^2) ≤ |(s : ℝ) / r - (s' : ℝ) / r'| := by
  have hi : s * r' - r * s' ≠ 0 := by
    intro he
    apply hne
    rw [← sub_eq_zero, div_sub_div _ _ hr.ne' hr'.ne']
    have hzero : (s : ℝ) * r' - (r : ℝ) * s' = 0 := by exact_mod_cast he
    rw [hzero, zero_div]
  have hcross : (1 : ℝ) ≤ |(s : ℝ) * r' - (r : ℝ) * s'| := by
    exact_mod_cast Int.one_le_abs hi
  have hprod : (r : ℝ) * r' ≤ 4 * X^2 := by
    calc
      _ ≤ (2 * X) * (2 * X) := mul_le_mul hX hX' hr'.le (hr.le.trans hX)
      _ = _ := by ring
  rw [div_sub_div _ _ hr.ne' hr'.ne', abs_div, abs_of_pos (mul_pos hr hr')]
  exact (div_le_div_of_nonneg_left zero_le_one (mul_pos hr hr') hprod).trans
    (div_le_div_of_nonneg_right hcross (mul_pos hr hr').le)

/-- Convert a homogeneous direction error to an error for the fraction itself. -/
theorem fraction_error {r s σ A X : ℝ} (hX : 0 < X) (hr : X ≤ r) (ha : |s - r * σ| ≤ A) :
    |σ - s / r| ≤ A / X := by
  have hr0 := hX.trans_le hr
  rw [abs_sub_comm, div_sub' hr0.ne', abs_div, abs_of_pos hr0]
  exact (div_le_div_of_nonneg_right ha hr0.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans ha) hX hr)

/-- §6.1. A fixed rational direction allows only this many starting slopes. -/
theorem groups_at_fraction (S : Finset ι) (σ : ι → ℝ) {g α A X : ℝ}
    (hg : 0 < g) (hA : 0 ≤ A) (hX : 0 < X)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g ≤ |σ i - σ j|)
    (approx : ∀ i ∈ S, |σ i - α| ≤ A / X) :
    (S.card : ℝ) ≤ 1 + 2 * A / (X * g) := by
  have hd : ∀ i ∈ S, ∀ j ∈ S, |σ i - σ j| ≤ 2 * A / X := by
    intro i hi j hj
    have := abs_sub_le (σ i) α (σ j)
    rw [abs_sub_comm α] at this
    rw [mul_div_assoc]
    linarith [approx i hi, approx j hj]
  rw [← div_div]
  exact card_le_of_gap S σ (by positivity) hg hd gap

/-- §6.2. Distinct rational values in a horizontal bin of width 1/X.
No assumption on the size of ρX is made. -/
theorem fractions_in_bin (S : Finset ι) (σ : ι → ℝ) (r s : ι → ℤ)
    {ρ A X : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hX : 0 < X) (hAX : A * X ≤ 1)
    (denom : ∀ i ∈ S, X ≤ (r i : ℝ) ∧ (r i : ℝ) ≤ 2 * X)
    (approx : ∀ i ∈ S, |σ i - (s i : ℝ) / r i| ≤ A / X)
    (osc : ∀ i ∈ S, ∀ j ∈ S, |σ i - σ j| ≤ 2 * ρ / X + 1 / X ^ 2) :
    ((S.image (fun i => (s i : ℝ) / r i)).card : ℝ) ≤ 13 + 8 * ρ * X := by
  let frac (i : ι) := (s i : ℝ) / r i
  let T := S.image frac
  have hd : ∀ x ∈ T, ∀ y ∈ T, |x - y| ≤ 2 * ρ / X + 1 / X ^ 2 + 2 * (A / X) := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have ha : |frac i - σ i| ≤ A / X := (abs_sub_comm _ _).trans_le (approx i hi)
    have hb : |σ j - frac j| ≤ A / X := approx j hj
    linarith [abs_sub_le (frac i) (σ i) (frac j), abs_sub_le (σ i) (σ j) (frac j), osc i hi j hj]
  have hs : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 / (4 * X^2) ≤ |x - y| := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact fraction_gap (hX.trans_le (denom i hi).1) (hX.trans_le (denom j hj).1)
      (denom i hi).2 (denom j hj).2
  calc
    (T.card : ℝ) ≤ 1 + (2 * ρ / X + 1 / X ^ 2 + 2 * (A / X)) / (1 / (4 * X ^ 2)) :=
      card_le_of_gap T id (by positivity) (by positivity) hd hs
    _ = 5 + 8 * ρ * X + 8 * (A * X) := by field_simp; ring
    _ ≤ _ := by linarith

/-- Count all groups in one horizontal bin by first counting the distinct
rational values, then the slopes giving each value. -/
theorem groups_in_bin (S : Finset ι) (σ : ι → ℝ) (r s : ι → ℤ)
    {ρ A X g : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hX : 0 < X) (hg : 0 < g) (hAX : A * X ≤ 1)
    (denom : ∀ i ∈ S, X ≤ (r i : ℝ) ∧ (r i : ℝ) ≤ 2 * X)
    (direction : ∀ i ∈ S, |(s i : ℝ) - (r i : ℝ) * σ i| ≤ A)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g ≤ |σ i - σ j|)
    (osc : ∀ i ∈ S, ∀ j ∈ S, |σ i - σ j| ≤ 2 * ρ / X + 1 / X ^ 2) :
    (S.card : ℝ) ≤ (13 + 8 * ρ * X) * (1 + 2 * A / (X * g)) := by
  let frac (i : ι) := (s i : ℝ) / r i
  have approx : ∀ i ∈ S, |σ i - frac i| ≤ A / X :=
    fun i hi => fraction_error hX (denom i hi).1 (direction i hi)
  have hc := fractions_in_bin S σ r s hρ hA hX hAX denom approx osc
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 + 2 * A / (X * g)))
  refine card_le_of_fibers S frac (S.image frac) (fun i hi => mem_image_of_mem frac hi) ?_
  intro α _
  apply groups_at_fraction _ σ (α := α) hg hA hX
  · intro i hi j hj
    exact gap i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  · intro i hi
    rw [← (mem_filter.mp hi).2]
    exact approx i (mem_filter.mp hi).1

/-- §6.3, with the factor needed in §9. Here X is the lower endpoint R₀ of
the denominator range. Horizontal bins are numbered from 0 to floor X, so t = 1
is included even when X is an integer. -/
theorem count_groups_at_scale (S : Finset ι) (t σ : ι → ℝ) (r s : ι → ℤ)
    {ρ A X R g : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hX : 1 ≤ X) (hXR : X ≤ R)
    (hg : 0 < g) (hAR : A * R ≤ 1) (ht : ∀ i ∈ S, t i ∈ unitSeg)
    (denom : ∀ i ∈ S, X ≤ (r i : ℝ) ∧ (r i : ℝ) ≤ 2 * X)
    (direction : ∀ i ∈ S, |(s i : ℝ) - (r i : ℝ) * σ i| ≤ A)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g ≤ |σ i - σ j|)
    (osc : ∀ i ∈ S, ∀ j ∈ S, |t i - t j| ≤ 1 / X →
      |σ i - σ j| ≤ 2 * ρ / X + 1 / X ^ 2) :
    (S.card : ℝ) ≤ 52 * (1 + ρ * R) * (R + A / g) := by
  let bin (i : ι) := ⌊t i * X⌋₊
  let T := range (⌊X⌋₊ + 1)
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hAX : A * X ≤ 1 := (mul_le_mul_of_nonneg_left hXR hA).trans hAR
  have hmap : ∀ i ∈ S, bin i ∈ T := by
    intro i hi
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (mul_le_of_le_one_left hX0.le (ht i hi).2))
  have hs : (T.card : ℝ) ≤ 2 * X := by
    simp only [T, card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hX0.le]
  have hosc : ∀ i ∈ S, ∀ j ∈ S, bin i = bin j → |σ i - σ j| ≤ 2 * ρ / X + 1 / X ^ 2 := by
    intro i hi j hj he
    apply osc i hi j hj
    have hm := floor_gap (mul_nonneg (ht i hi).1 hX0.le) (mul_nonneg (ht j hj).1 hX0.le) he
    rw [← sub_mul, abs_mul, abs_of_pos hX0] at hm
    exact (le_div_iff₀ hX0).mpr hm.le
  calc
    (S.card : ℝ) ≤ T.card * ((13 + 8 * ρ * X) * (1 + 2 * A / (X * g))) := by
      apply card_le_of_fibers S bin T hmap
      intro b _
      apply groups_in_bin _ σ r s hρ hA hX0 hg hAX
      · exact fun i hi => denom i (mem_filter.mp hi).1
      · exact fun i hi => direction i (mem_filter.mp hi).1
      · exact fun i hi j hj => gap i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      · exact fun i hi j hj => hosc i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
          ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    _ ≤ 2 * X * ((13 + 8 * ρ * X) * (1 + 2 * A / (X * g))) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 2 * (13 + 8 * ρ * X) * (X + 2 * (A / g)) := by field_simp
    _ ≤ 2 * (13 * (1 + ρ * R)) * (2 * (R + A / g)) := by
      have hR : 0 < R := hX0.trans_le hXR
      gcongr
      · linarith [mul_le_mul_of_nonneg_left hXR hρ, mul_nonneg hρ hR.le]
      · linarith
    _ = _ := by ring

end ConvexGraph.Counting
