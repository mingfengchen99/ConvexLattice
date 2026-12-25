import ConvexGraph.Groups

/-!
# §7. Discarding short groups of large variation

Use superadditivity on ordered intervals. Gaps between consecutive groups
are allowed, so the estimate also applies to an arbitrary subfamily.
-/

namespace ConvexGraph.Groups

open Finset
variable {f : ℝ → ℝ} {N H : ℝ} {L : ℕ}

/-- The variations over any subfamily of complete groups sum to at most
the total variation on the unit interval. -/
theorem sum_variation (hN : 0 < N) (g : ℝ → ℝ) (T : Finset (Index (hits f N) L)) :
    ∑ i ∈ T, eVariationOn g (Set.Icc (param (hits f N) L N i)
      ((finish (hits f N) L i : ℝ) / N)) ≤ eVariationOn g unitSeg := by
  let a := param (hits f N) L N
  let b := fun i => (finish (hits f N) L i : ℝ) / N
  suffices aux : ∀ t : ℝ, (∀ i ∈ T, b i ≤ t) →
      ∑ i ∈ T, eVariationOn g (Set.Icc (a i) (b i)) ≤ eVariationOn g (Set.Icc 0 t) from
    aux 1 (fun i _ => (hit_mem_unitSeg hN (finish_mem i)).2)
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert i T htop ih =>
    intro t ht
    have hnot : i ∉ T := fun h => (lt_irrefl i) (htop i h)
    have hprev : ∀ j ∈ T, b j ≤ a i := by
      intro j hj
      exact div_le_div_of_nonneg_right (by exact_mod_cast (finish_lt_start (htop j hj)).le) hN.le
    have ha : 0 ≤ a i := (param_mem hN i).1
    have hab : a i ≤ b i := by
      have h : start (hits f N) L i ≤ finish (hits f N) L i :=
        (point_strictMono i).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) hN.le
    have hb := ht i (mem_insert_self _ _)
    rw [sum_insert hnot, add_comm]
    refine (add_le_add_left (ih _ hprev) _).trans ?_
    refine (eVariationOn.add_le_union g (fun _ hx _ hy => hx.2.trans hy.1)).trans ?_
    exact eVariationOn.mono g (Set.union_subset
      (Set.Icc_subset_Icc le_rfl (hab.trans hb)) (Set.Icc_subset_Icc ha hb))

/-- The BV hypothesis removes at most N/H short groups, irrespective of
the group length and the curvature scales. -/
theorem exists_good_groups (hN : 0 < N) (hH : 0 < H)
    (hv : eVariationOn (jet 3 f) unitSeg ≤ ENNReal.ofReal 1) :
    ∃ S : Finset (Index (hits f N) L), S ⊆ short (hits f N) L H ∧
      ((short (hits f N) L H \ S).card : ℝ) ≤ N / H ∧
      ∀ i ∈ S, eVariationOn (jet 3 f) (Set.Icc (param (hits f N) L N i)
        ((finish (hits f N) L i : ℝ) / N)) ≤ ENNReal.ofReal (H / N) := by
  let V := fun i => eVariationOn (jet 3 f) (Set.Icc (param (hits f N) L N i)
    ((finish (hits f N) L i : ℝ) / N))
  let S := (short (hits f N) L H).filter fun i => V i ≤ ENNReal.ofReal (H / N)
  let T := short (hits f N) L H \ S
  refine ⟨S, filter_subset _ _, ?_, fun _ hi => (mem_filter.mp hi).2⟩
  have hc : ENNReal.ofReal ((T.card : ℝ) * (H / N)) ≤ ENNReal.ofReal 1 := by
    calc
      _ = ∑ _i ∈ T, ENNReal.ofReal (H / N) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, V i := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi', hn⟩ := mem_sdiff.mp hi
        exact (lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hi', h⟩))).le
      _ ≤ _ := (sum_variation hN (jet 3 f) T).trans hv
  rw [ENNReal.ofReal_le_ofReal_iff zero_le_one, ← mul_div_assoc, div_le_iff₀ hN, one_mul] at hc
  exact (le_div_iff₀ hH).mpr hc

end ConvexGraph.Groups
