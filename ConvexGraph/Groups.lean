import ConvexGraph.Triangle

/-!
# §2.2. Ordered groups, their spans and the discarded tail

Partition all horizontal coordinates before sorting groups by initial curvature.
The estimates apply to arbitrary subsets of the full groups.
-/

noncomputable section
namespace ConvexGraph.Groups

open Finset
variable {S : Finset ℕ} {L : ℕ} {N H : ℝ}

/-- The indices of complete groups. -/
abbrev Index (S : Finset ℕ) (L : ℕ) := Fin (S.card / L)

theorem length_pos (i : Index S L) : 0 < L := by
  by_contra! h
  have := i.isLt
  simp [Nat.eq_zero_of_le_zero h] at this

private theorem index_bound (i : Index S L) (j : Fin L) :
    i.val * L + j.val < (i.val + 1) * L := by
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left j.isLt _

/-- The j-th point of the i-th full group. -/
def point (S : Finset ℕ) (L : ℕ) (i : Index S L) (j : Fin L) : ℕ :=
  S.orderEmbOfFin rfl ⟨i.val * L + j.val, (index_bound i j).trans_le
    ((Nat.mul_le_mul_right L i.isLt).trans (Nat.div_mul_le_self S.card L))⟩

theorem point_mem (i : Index S L) (j : Fin L) : point S L i j ∈ S :=
  S.orderEmbOfFin_mem rfl _

theorem point_strictMono (i : Index S L) : StrictMono (point S L i) := by
  intro j j' h
  apply (S.orderEmbOfFin rfl).strictMono
  exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.lt_def.mp h) _)

theorem ordered {i i' : Index S L} (h : i < i') (j j' : Fin L) :
    point S L i j < point S L i' j' := by
  apply (S.orderEmbOfFin rfl).strictMono
  apply Fin.mk_lt_mk.mpr
  exact (index_bound i j).trans_le ((Nat.mul_le_mul_right L (Fin.lt_def.mp h)).trans
    (Nat.le_add_right _ _))

def start (S : Finset ℕ) (L : ℕ) (i : Index S L) : ℕ :=
  point S L i ⟨0, length_pos i⟩

def finish (S : Finset ℕ) (L : ℕ) (i : Index S L) : ℕ :=
  point S L i ⟨L - 1, Nat.sub_lt (length_pos i) Nat.one_pos⟩

def span (S : Finset ℕ) (L : ℕ) (i : Index S L) : ℝ :=
  (finish S L i : ℝ) - start S L i

def param (S : Finset ℕ) (L : ℕ) (N : ℝ) (i : Index S L) : ℝ :=
  (start S L i : ℝ) / N

theorem start_mem (i : Index S L) : start S L i ∈ S := point_mem i _
theorem finish_mem (i : Index S L) : finish S L i ∈ S := point_mem i _

theorem finish_lt_start {i j : Index S L} (h : i < j) : finish S L i < start S L j :=
  ordered h _ _

theorem span_ge_one (hL : 2 ≤ L) (i : Index S L) : 1 ≤ span S L i := by
  have h : start S L i < finish S L i := by
    apply point_strictMono i
    exact Fin.mk_lt_mk.mpr (by omega)
  have he : (start S L i : ℝ) + 1 ≤ finish S L i := by exact_mod_cast h
  unfold span
  linarith

/-- Normalized starting parameters are separated by the span of the earlier group. -/
theorem param_spacing (hN : 0 < N) {i j : Index S L} (hne : i ≠ j) :
    min (span S L i) (span S L j) / N ≤ |param S L N i - param S L N j| := by
  have aux {a b : Index S L} (h : a < b) : span S L a / N ≤ param S L N b - param S L N a := by
    unfold span param
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (sub_le_sub (by exact_mod_cast (finish_lt_start h).le) le_rfl) hN.le
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]
    exact (div_le_div_of_nonneg_right (min_le_left _ _) hN.le).trans
      ((aux h).trans (le_abs_self _))
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) hN.le).trans
      ((aux h).trans (le_abs_self _))

/-- Disjointness by order bounds the total span of any chosen full groups. -/
theorem sum_spans (T : Finset (Index S L)) (hN : 0 ≤ N)
    (ht : ∀ i ∈ T, (finish S L i : ℝ) ≤ N) : ∑ i ∈ T, span S L i ≤ N := by
  induction T using Finset.induction_on_max generalizing N with
  | empty => simpa
  | insert i T htop ih =>
    have hnot : i ∉ T := fun h => (lt_irrefl i) (htop i h)
    have hbefore : ∀ j ∈ T, (finish S L j : ℝ) ≤ start S L i := by
      intro j hj
      exact_mod_cast (finish_lt_start (htop j hj)).le
    have hsum := ih (Nat.cast_nonneg _) hbefore
    rw [sum_insert hnot, span]
    linarith only [hsum, ht i (mem_insert_self _ _)]

/-- The long groups cost at most N/H, with no curvature multiplicity. -/
theorem long_groups (T : Finset (Index S L)) (hN : 0 ≤ N) (hH : 0 < H)
    (hs : ∀ x ∈ S, (x : ℝ) ≤ N) (ht : ∀ i ∈ T, H ≤ span S L i) :
    (T.card : ℝ) ≤ N / H := by
  rw [le_div_iff₀ hH]
  calc
    _ = ∑ _i ∈ T, H := by simp
    _ ≤ ∑ i ∈ T, span S L i := sum_le_sum ht
    _ ≤ N := sum_spans T hN (fun i _ => hs _ (finish_mem i))

def short (S : Finset ℕ) (L : ℕ) (H : ℝ) :=
  Finset.univ.filter fun i : Index S L => span S L i ≤ H

/-- All points are accounted for by short groups, long groups, and a tail of
strictly fewer than L points. -/
theorem card_le_short (hL : 0 < L) (hN : 0 ≤ N) (hH : 0 < H)
    (hs : ∀ x ∈ S, (x : ℝ) ≤ N) :
    (S.card : ℝ) ≤ L * ((short S L H).card + N / H + 1) := by
  let T := Finset.univ.filter fun i : Index S L => ¬ span S L i ≤ H
  have he : (short S L H).card + T.card = S.card / L := by
    unfold short T
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hcard : S.card ≤ L * ((short S L H).card + T.card + 1) := by
    rw [he, Nat.mul_add, Nat.mul_one]
    exact (Nat.div_add_mod S.card L).symm.trans_le
      (Nat.add_le_add_left (Nat.mod_lt _ hL).le _)
  have hc : (S.card : ℝ) ≤ L * (((short S L H).card : ℝ) + T.card + 1) := by exact_mod_cast hcard
  have hlong := long_groups T hN hH hs (fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le)
  exact hc.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hlong) le_rfl) (Nat.cast_nonneg _))

/-- The normalized start lies in the domain of f. -/
theorem param_mem {f : ℝ → ℝ} (hN : 0 < N) (i : Index (hits f N) L) :
    param (hits f N) L N i ∈ unitSeg :=
  hit_mem_unitSeg hN (start_mem i)

/-- A full short group has high initial curvature by the triangle estimate. -/
theorem short_curvature {f : ℝ → ℝ} (hN : 0 < N) (hL : 3 ≤ L) (hH : H ≤ Real.sqrt N)
    (hf : Regular 3 1 f) {i : Index (hits f N) L} (hi : i ∈ short (hits f N) L H) :
    1 / Real.sqrt N < jet 2 f (param (hits f N) L N i) := by
  let mid : Fin L := ⟨1, by omega⟩
  have h₁ : start (hits f N) L i < point (hits f N) L i mid :=
    point_strictMono i (Fin.mk_lt_mk.mpr (by decide : 0 < (1:ℕ)))
  have h₂ : point (hits f N) L i mid < finish (hits f N) L i :=
    point_strictMono i (Fin.mk_lt_mk.mpr (show 1 < L - 1 by omega))
  by_contra! h
  have hspan := low_curvature_span hN hf le_rfl (start_mem i) (point_mem i mid)
    (finish_mem i) h₁ h₂ h
  exact hspan.not_ge (((mem_filter.mp hi).2).trans hH)

end ConvexGraph.Groups
