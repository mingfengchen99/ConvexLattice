import ConvexGraph.CountingScales
import ConvexGraph.Rescale
import ConvexGraph.Variation

/-!
# §§6–7. Reduction of Theorems 1.1 and 1.2 to a local estimate

The local direction estimate concerns just one group with small variation.
The counting, exceptional groups, small scales and rescaling are handled here.
-/

noncomputable section

namespace ConvexGraph

open Groups

/-- Two local hypotheses. The curvature lower bound follows from §2. -/
def GoodShort {f : ℝ → ℝ} {N : ℝ} {L : ℕ} (H : ℝ) (i : Index (hits f N) L) : Prop :=
  i ∈ short (hits f N) L H ∧
  eVariationOn (jet 3 f) (Set.Icc (param (hits f N) L N i)
    ((finish (hits f N) L i : ℝ) / N)) ≤ ENNReal.ofReal (H / N)

/-- The denominator may be bounded using H² in place of Hh, but the
approximation error must still use the actual span h. -/
def GroupDirection {f : ℝ → ℝ} {N : ℝ} {L : ℕ} (H M : ℝ)
    (i : Index (hits f N) L) : Prop :=
  let t := param (hits f N) L N i
  ∃ r s : ℤ, 1 ≤ (r : ℝ) ∧ (r : ℝ) * jet 2 f t ≤ M * H ^ 2 / N ∧
    |(s : ℝ) - (r : ℝ) * jet 1 f t| ≤ M * jet 2 f t * Groups.span (hits f N) L i ^ 2 / N

/-- Local estimate, with all parameters uniform in the function and scale. -/
def BVLocalDirections : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (L : ℕ) (τ η C N₀ : ℝ), 3 ≤ L ∧ τ ≤ ε ∧ 0 < η ∧ η < τ ∧ 0 < C ∧
    ∀ f : ℝ → ℝ, BVSeparate 1 f → ∀ N ≥ N₀, 2 ≤ N →
      ∀ i : Index (hits f N) L, GoodShort (N ^ (1 / 2 - τ)) i →
        GroupDirection (N ^ (1 / 2 - τ)) (C * N ^ η) i

theorem good_directions_of_local {f : ℝ → ℝ} {N τ η C : ℝ} {L : ℕ}
    (hf : BVSeparate 1 f) (hN : 0 < N)
    (hd : ∀ i : Index (hits f N) L, GoodShort (N ^ (1 / 2 - τ)) i →
      GroupDirection (N ^ (1 / 2 - τ)) (C * N ^ η) i) :
    Counting.HasGoodDirections f N L τ η C := by
  let H := N ^ (1 / 2 - τ)
  obtain ⟨S,hs,hb,hv⟩ := exists_good_groups (L := L) hN (show 0 < H by unfold H; positivity) hf.2
  have he (i) (hi : i ∈ S) := hd i ⟨hs hi, hv i hi⟩
  unfold GroupDirection at he
  dsimp only at he
  choose! r s hrs using he
  exact ⟨S,r,s,hs,hb,hrs⟩

theorem bvCore_of_local_directions (hd : BVLocalDirections) : BVCore := by
  apply bvCore_of_normalized
  intro ε hε
  obtain ⟨L,τ,η,C,N₀,hL,hτε,hη,hτη,hC,h⟩ := hd ε hε
  obtain ⟨K,hK,hcount⟩ := Counting.uniform_count_of_directions N₀ hL hη.le hτη hC.le
  refine ⟨K,hK,?_⟩
  intro f hf N hN
  have hn : 1 ≤ N := by linarith
  refine (hcount f hf.1 N hN (fun hb =>
    good_directions_of_local hf (zero_lt_one.trans_le hn) (h f hf N hb hN))).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
    (by linarith only [hτε])) hK.le

/-- Conditional on the local direction estimate. -/
theorem main_of_local_directions (hd : BVLocalDirections) : MainBV ∧ MainLip ∧ MainC4 :=
  main_of_core (bvCore_of_local_directions hd)

end ConvexGraph
