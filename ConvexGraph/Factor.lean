import ConvexGraph.Coordinates
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Group.Irreducible.Lemmas

/-!
# §3.4. A primitive factor with many incidences

Choose a rational divisor of smallest degree having more than its degree times j
incidences. A minimal nonzero integral coordinate then gives a primitive representative.
-/

noncomputable section

namespace ConvexGraph.Packing

open ConvexGraph.Adapted MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- Number of rational points in the indexed family at which a polynomial vanishes.
The counting argument is insensitive to repetitions and needs no distinctness hypothesis. -/
def zeroCount (p : ι → Fin 2 → ℚ) (F : MvPolynomial (Fin 2) ℚ) : ℕ :=
  (Finset.univ.filter (fun i => eval (p i) F = 0)).card

theorem zeroCount_mul_le (p : ι → Fin 2 → ℚ) (F G : MvPolynomial (Fin 2) ℚ) :
    zeroCount p (F * G) ≤ zeroCount p F + zeroCount p G := by
  classical
  simp only [zeroCount, map_mul, mul_eq_zero, Finset.filter_or]
  exact Finset.card_union_le _ _

theorem degree_pos_of_nonunit {F : MvPolynomial (Fin 2) ℚ} (h : F ≠ 0)
    (hu : ¬ IsUnit F) : 0 < F.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : coeff 0 F ≠ 0 := by
    intro hz
    exact h (he.trans (by rw [hz, map_zero]))
  exact hu (he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map (C : ℚ →+* MvPolynomial (Fin 2) ℚ))

/-- The selected polynomial is a genuine rational divisor of Q. -/
theorem select_rational_factor (p : ι → Fin 2 → ℚ) (j : ℕ) {Q : MvPolynomial (Fin 2) ℚ}
    (hne : Q ≠ 0) (hm : Q.totalDegree * j < zeroCount p Q) :
    ∃ F : MvPolynomial (Fin 2) ℚ, F ∣ Q ∧ Irreducible F ∧ F.totalDegree ≤ Q.totalDegree ∧
      F.totalDegree * j < zeroCount p F := by
  classical
  let good := fun n : ℕ => ∃ F : MvPolynomial (Fin 2) ℚ,
    F ∣ Q ∧ F ≠ 0 ∧ F.totalDegree = n ∧ n * j < zeroCount p F
  have hQ : good Q.totalDegree := ⟨Q, dvd_refl _, hne, rfl, hm⟩
  have hn : ∃ n, good n := ⟨_, hQ⟩
  obtain ⟨F, hFQ, hF, hdeg, hmany⟩ := Nat.find_spec hn
  have hmin (A : MvPolynomial (Fin 2) ℚ) (hAQ : A ∣ Q) (hA : A ≠ 0)
      (hle : A.totalDegree < F.totalDegree) : zeroCount p A ≤ A.totalDegree * j := by
    by_contra! hm'
    rw [hdeg] at hle
    exact Nat.find_min hn hle ⟨A, hAQ, hA, rfl, hm'⟩
  rw [← hdeg] at hmany
  refine ⟨F, hFQ, ⟨?_, ?_⟩, hdeg.trans_le (Nat.find_min' hn hQ), hmany⟩
  · intro hu
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hmany)
    exact (hu.map (eval (p i))).ne_zero (Finset.mem_filter.mp hi).2
  · intro A B he
    by_contra! hu
    have hn' : A * B ≠ 0 := he ▸ hF
    have hA := left_ne_zero_of_mul hn'
    have hB := right_ne_zero_of_mul hn'
    have ha := degree_pos_of_nonunit hA hu.1
    have hb := degree_pos_of_nonunit hB hu.2
    have hsum : F.totalDegree = A.totalDegree + B.totalDegree := by
      rw [he, totalDegree_mul_of_isDomain hA hB]
    have hAB : A * B ∣ Q := he ▸ hFQ
    have ha' := hmin A ((dvd_mul_right A B).trans hAB) hA (by omega)
    have hb' := hmin B ((dvd_mul_left B A).trans hAB) hB (by omega)
    apply hmany.not_ge
    rw [hsum, add_mul, he]
    exact (zeroCount_mul_le p A B).trans (Nat.add_le_add ha' hb')

/-- Clear all denominators by one positive integer. -/
theorem clear_denominators (c : ι → ℚ) :
    ∃ (a : ℚ) (x : ι → ℤ), a ≠ 0 ∧ ∀ i, (x i : ℚ) = a * c i := by
  let n := ∏ i, (c i).den
  have hp : 0 < n := Finset.prod_pos fun i _ => (c i).den_pos
  have hd (i : ι) : (c i).den ∣ n :=
    Finset.dvd_prod_of_mem (fun j => (c j).den) (Finset.mem_univ i)
  choose k hk using hd
  refine ⟨n, fun i => (k i : ℤ) * (c i).num, by exact_mod_cast hp.ne', ?_⟩
  intro i
  rw [hk i]
  push_cast
  rw [mul_comm ((c i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- Choose a scaled integral vector with minimal absolute value in one fixed
nonzero coordinate. A common prime divisor would give a smaller one. -/
theorem primitive_representative {e : ℕ} {c : Idx e → ℚ} (hc : c ≠ 0) :
    ∃ (a : ℚ) (φ : Idx e → ℤ), a ≠ 0 ∧ Primitive φ ∧ ∀ i, (φ i : ℚ) = a * c i := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  change c i₀ ≠ 0 at hi₀
  let good := fun n : ℕ => ∃ (a : ℚ) (φ : Idx e → ℤ),
    a ≠ 0 ∧ (∀ i, (φ i : ℚ) = a * c i) ∧ (φ i₀).natAbs = n
  have hex : ∃ n, good n := by
    obtain ⟨a, φ, ha, hφ⟩ := clear_denominators c
    exact ⟨_, a, φ, ha, hφ, rfl⟩
  obtain ⟨a, φ, ha, hφ, he⟩ := Nat.find_spec hex
  refine ⟨a, φ, ha, ?_, hφ⟩
  intro p hp
  by_contra! h
  choose ψ hψ using h
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hψ' (i) : (ψ i : ℚ) = (a / p) * c i := by
    rw [div_mul_eq_mul_div, eq_div_iff hpQ, ← hφ, hψ]
    push_cast
    ring
  have hane := div_ne_zero ha hpQ
  have hpos : 0 < (ψ i₀).natAbs := by
    apply Int.natAbs_pos.mpr
    intro hz
    have h' := hψ' i₀
    rw [hz, Int.cast_zero] at h'
    exact mul_ne_zero hane hi₀ h'.symm
  have hlt : (ψ i₀).natAbs < Nat.find hex := by
    rw [← he, hψ, Int.natAbs_mul, Int.natAbs_natCast]
    have ht := Nat.mul_le_mul_right (ψ i₀).natAbs hp.two_le
    omega
  exact Nat.find_min hex hlt ⟨a / p, ψ, hane, hψ', rfl⟩

theorem primitive_polynomial {F : MvPolynomial (Fin 2) ℚ} (hF : Irreducible F) :
    ∃ (a : ℚ) (φ : Idx F.totalDegree → ℤ), a ≠ 0 ∧ Primitive φ ∧
      toPoly (fun i => (φ i : ℚ)) = C a * F := by
  let c : Idx F.totalDegree → ℚ := fun i => coeff (exponent i) F
  have he : toPoly c = F := toPoly_coeff le_rfl
  have hc : c ≠ 0 := by
    intro hz
    exact hF.ne_zero (he.symm.trans (by rw [hz, toPoly_zero]))
  obtain ⟨a, φ, ha, hp, hφ⟩ := primitive_representative hc
  refine ⟨a, φ, ha, hp, ?_⟩
  calc
    _ = C a * toPoly c := by
      simp only [toPoly, Finset.mul_sum, C_mul_monomial, hφ]
    _ = C a * F := by rw [he]

/-- §3.4. Feed a nonzero rational covering polynomial to the coefficient estimate. -/
theorem select_primitive_factor (X Y : ι → ℤ) (j D : ℕ)
    (hM : D * j < Fintype.card ι)
    (hQ : ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
      ∀ i, eval ![(X i : ℚ), (Y i : ℚ)] Q = 0) :
    ∃ e ≤ D, ∃ φ : Idx e → ℤ,
      Primitive φ ∧ Irreducible (toPoly (fun i => (φ i : ℚ))) ∧
      (toPoly (fun i => (φ i : ℚ))).totalDegree = e ∧
      e * j < (Finset.univ.filter (fun i => mon e (X i) (Y i) ⬝ᵥ φ = 0)).card := by
  obtain ⟨Q, hne, hdeg, hvan⟩ := hQ
  let p := fun i => ![(X i : ℚ), (Y i : ℚ)]
  have hm : Q.totalDegree * j < zeroCount p Q := by
    have hc : zeroCount p Q = Fintype.card ι := by
      simp [zeroCount, p, hvan]
    rw [hc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right j hdeg) hM
  obtain ⟨F, _, hF, hd, hn⟩ := select_rational_factor p j hne hm
  obtain ⟨a, φ, ha, hp, he⟩ := primitive_polynomial hF
  have hu : IsUnit (C a : MvPolynomial (Fin 2) ℚ) := (isUnit_iff_ne_zero.mpr ha).map C
  refine ⟨F.totalDegree, hd.trans hdeg, φ, hp, ?_, ?_, ?_⟩
  · rw [he]
    exact (irreducible_isUnit_mul hu).mpr hF
  · rw [he, totalDegree_mul_of_isDomain hu.ne_zero hF.ne_zero, totalDegree_C, zero_add]
  · apply lt_of_lt_of_le hn
    apply Finset.card_le_card
    intro i hi
    have hFi := (Finset.mem_filter.mp hi).2
    have hev : eval (p i) (toPoly (fun j => (φ j : ℚ))) = 0 := by
      rw [he, map_mul, hFi, mul_zero]
    rw [eval_toPoly] at hev
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply Int.cast_injective (α := ℚ)
    simpa [p, dotProduct, mon] using hev

end ConvexGraph.Packing
