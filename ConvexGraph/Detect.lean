import ConvexGraph.LeadingValue
import ConvexGraph.Coordinates

/-!
# §5. A bounded integer direction detecting the highest homogeneous part

On a line, interpolation at 0 through e determines a polynomial of degree ≤ e.
Use two such lines of interpolation in independent lattice coordinates. This
avoids any exceptional slope in dehomogenizing the binary form.
-/

noncomputable section

open ConvexGraph.Adapted Matrix

namespace ConvexGraph.Packing

variable {e : ℕ}

private def topCoeffs (φ : Idx e → ℤ) : Idx e → ℚ :=
  fun i => if i.val.1 + i.val.2 = e then (φ i : ℚ) else 0

private theorem topCoeffs_ne {φ : Idx e → ℤ} (he : 0 < e)
    (hdeg : (toPoly (fun i => (φ i : ℚ))).totalDegree = e) : topCoeffs φ ≠ 0 := by
  intro hz
  have hd : (toPoly (fun i => (φ i : ℚ))).totalDegree ≤ e - 1 := by
    rw [totalDegree_bivar]
    intro m hm
    rw [MvPolynomial.mem_support_iff, toPoly, MvPolynomial.coeff_sum] at hm
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [MvPolynomial.coeff_monomial] at hi
    by_cases h : exponent i = m
    · have hne : i.val.1 + i.val.2 ≠ e := by
        intro htop
        have hzero := congrFun hz i
        simp only [topCoeffs, if_pos htop, Pi.zero_apply] at hzero
        exact hi ((if_pos h).trans hzero)
      have := i.property
      rw [← h]
      simpa [exponent] using (show i.val.1 + i.val.2 ≤ e - 1 by omega)
    · exact False.elim (hi (if_neg h))
  omega

private theorem top_eval (φ : Idx e → ℤ) (r s : ℤ) :
    mon e (r : ℚ) (s : ℚ) ⬝ᵥ topCoeffs φ = (leadingValue φ r s : ℚ) := by
  simp only [dotProduct, leadingValue, mon, topCoeffs, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp
  ring

open Polynomial in
private theorem line_vanish (w : Idx e → ℚ) (a b u v : ℚ)
    (hz : ∀ i : Fin (e+1), mon e (a + u * i.val) (b + v * i.val) ⬝ᵥ w = 0) :
    ∀ x : ℚ, mon e (a + u * x) (b + v * x) ⬝ᵥ w = 0 := by
  let L := fun p q : ℚ => C p + C q * X
  have hL (p q : ℚ) : (L p q).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  let p := ∑ i : Idx e, C (w i) * (L a u ^ i.val.1 * L b v ^ i.val.2)
  have heval (x : ℚ) : p.eval x = mon e (a + u * x) (b + v * x) ⬝ᵥ w := by
    simp only [p, eval_finsetSum, eval_mul, eval_pow, L, eval_add, eval_C, eval_X, dotProduct, mon]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hp : p.natDegree ≤ e := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_pow, natDegree_pow]
    exact (Nat.add_le_add (mul_le_of_le_one_right (Nat.zero_le _) (hL a u))
      (mul_le_of_le_one_right (Nat.zero_le _) (hL b v))).trans i.property
  have hp0 : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun i : Fin (e+1) => (i.val : ℚ))
    (fun _ _ h => Fin.ext (Nat.cast_injective (R := ℚ) h))
    (fun i => (heval _).trans (hz i)) (by rw [Fintype.card_fin]; omega)
  intro x
  rw [← heval, hp0, eval_zero]

/-- In a square of side e in any two independent integer directions,
some point has a nonzero (and hence at least unit absolute) leading value. -/
theorem detect_leading {φ : Idx e → ℤ} (he : 0 < e)
    (hdeg : (toPoly (fun i => (φ i : ℚ))).totalDegree = e)
    {r s u v : ℤ} (hdet : r*v-s*u ≠ 0) :
    ∃ a b : ℕ, a ≤ e ∧ b ≤ e ∧
      leadingValue φ ((a : ℤ) * r + b * u) ((a : ℤ) * s + b * v) ≠ 0 := by
  by_contra! hz
  let w := topCoeffs φ
  have ha (i : Fin (e+1)) (y : ℚ) :
      mon e ((r : ℚ) * i.val + u * y) ((s : ℚ) * i.val + v * y) ⬝ᵥ w = 0 := by
    refine line_vanish w _ _ _ _ ?_ y
    intro j
    have h := (top_eval φ _ _).trans (congrArg (Int.castRingHom ℚ)
      (hz i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)))
    change mon e _ _ ⬝ᵥ w = ((0 : ℤ) : ℚ) at h
    push_cast at h
    simpa only [mul_comm (r : ℚ), mul_comm (s : ℚ), mul_comm (u : ℚ), mul_comm (v : ℚ)]
      using h
  have hall (x y : ℚ) :
      mon e ((u : ℚ) * y + r * x) ((v : ℚ) * y + s * x) ⬝ᵥ w = 0 := by
    refine line_vanish w _ _ _ _ ?_ x
    intro i
    rw [add_comm, add_comm ((v : ℚ) * y)]
    exact ha i y
  apply topCoeffs_ne he hdeg
  apply coeff_eq_of_eval_eq
  intro x y
  rw [dotProduct_zero]
  have hd : (r : ℚ)*v - s*u ≠ 0 := by exact_mod_cast hdet
  let a := (x*v-y*u) / ((r : ℚ)*v-s*u)
  let b := (y*r-x*s) / ((r : ℚ)*v-s*u)
  have hx : (u : ℚ) * b + r * a = x := by
    unfold a b
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]
    ring
  have hy : (v : ℚ) * b + s * a = y := by
    unfold a b
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]
    ring
  simpa only [hx, hy] using hall a b

end ConvexGraph.Packing
