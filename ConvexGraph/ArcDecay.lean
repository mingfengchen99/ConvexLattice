import ConvexGraph.ArcLengths
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# §8.2. Scaling and decay of derivatives along the arcs

Each differentiation introduces an inverse horizontal scale u⁻².
This costs at most a polynomial in the arc index at each fixed order,
so the vertical factor 16⁻⁽ⁱ⁺¹⁾ dominates the derivative bounds.
-/

namespace ConvexGraph.Endpoint

open Filter Topology

private theorem inv_width_sq_le (i : ℕ) :
    (width i ^ 2)⁻¹ ≤ 9 * ((i : ℝ) + 4)^3 := by
  have he : (level i : ℝ) + 1 ≤ (i : ℝ) + 4 := by
    exact_mod_cast Nat.log_lt_self 4 (show i + 4 ≠ 0 by omega)
  have hp := width_pos i
  rw [← inv_pow]
  calc
    _ ≤ (3 * Real.sqrt ((i : ℝ) + 4) * ((i : ℝ) + 4))^2 :=
      pow_le_pow_left₀ (by positivity)
        ((width_inv_le i).trans (mul_le_mul_of_nonneg_left he (by positivity))) _
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- Uniform decay of the factor multiplying the r-th derivative of a
fixed model function, including r = 0. -/
theorem width_decay (r : ℕ) :
    Tendsto (fun i : ℕ => ((16 : ℝ)^(i+1))⁻¹ * width i * ((width i ^ 2)⁻¹)^r)
      atTop (𝓝 0) := by
  have hl := (tendsto_pow_const_div_const_pow_of_one_lt (3*r)
    (by norm_num : (1 : ℝ) < 16)).comp (tendsto_add_atTop_nat 4)
  have hb := hl.const_mul ((16 : ℝ)^3 * 9^r)
  rw [mul_zero] at hb
  refine squeeze_zero (fun i => by have := width_pos i; positivity) ?_ hb
  intro i
  have hu : width i ≤ 1 := by
    rw [width, div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  calc
    _ ≤ ((16 : ℝ)^(i+1))⁻¹ * 1 * (9 * ((i : ℝ) + 4)^3)^r := by
      have := inv_width_sq_le i
      gcongr
    _ = _ := by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
      rw [show (16 : ℝ)^(i+4) = 16^(i+1) * 16^3 from pow_add _ (i+1) 3,
        mul_pow _ _ r, pow_mul _ 3 r]
      field_simp

private theorem iteratedDeriv_dilate (F : ℝ → ℝ) (c : ℝ) (r : ℕ) (z : ℝ) :
    iteratedDeriv r (fun x => F (c*x)) z = c^r * iteratedDeriv r F (c*z) := by
  induction r generalizing F with
  | zero => simp
  | succ r ih =>
    have he : deriv (fun x => F (c*x)) = fun x => c * deriv F (c*x) :=
      funext (fun x => deriv_comp_mul_left c F x)
    rw [iteratedDeriv_succ', iteratedDeriv_succ', he, iteratedDeriv_const_mul_field,
      ih, pow_succ']
    ring

/-- Translation and scaling of the model arc. The identity also holds for
the totalized derivative at points where differentiability fails. -/
theorem scaled_deriv (F : ℝ → ℝ) (x y a u : ℝ) (hu : 0 < u) (r : ℕ) (hr : 0 < r)
    (t : ℝ) :
    iteratedDeriv r (fun z => y + a * u * F ((z-x)/u^2)) t =
      a * u * ((u ^ 2)⁻¹)^r * iteratedDeriv r F ((t-x)/u^2) := by
  have he (z : ℝ) : (z-x)/u^2 = (u^2)⁻¹ * (z-x) := by field_simp
  rw [iteratedDeriv_const_add hr y, iteratedDeriv_const_mul_field (a*u)]
  simp_rw [he]
  rw [iteratedDeriv_comp_sub_const r (fun z => F ((u^2)⁻¹ * z)) x]
  dsimp only
  rw [iteratedDeriv_dilate, mul_assoc (a*u)]

end ConvexGraph.Endpoint
