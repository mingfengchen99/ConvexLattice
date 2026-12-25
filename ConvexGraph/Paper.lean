import ConvexGraph.Main
import ConvexGraph.PaperNorm
import Mathlib.Data.Set.Card

/-!
# Theorems 1.1 and 1.2 with integer abscissae

The finite enumeration in the proof counts exactly the set in the paper,
including 0 and the right endpoint when it is an integer. The supremum over
derivatives and total variation are taken in the extended nonnegative reals.
-/

noncomputable section

namespace ConvexGraph

/-- Horizontal coordinates in the definition of S_N(f). -/
def latticeAbscissae (f : ℝ → ℝ) (N : ℝ) : Set ℤ :=
  {x | (x : ℝ) ∈ Set.Icc (0 : ℝ) N ∧ ∃ y : ℤ, N * f ((x : ℝ) / N) = (y : ℝ)}

theorem latticeAbscissae_eq_image (f : ℝ → ℝ) {N : ℝ} (hN : 0 ≤ N) :
    latticeAbscissae f N = (fun x : ℕ => (x : ℤ)) '' (hits f N : Set ℕ) := by
  ext x
  constructor
  · rintro ⟨⟨hx, hx'⟩, hy⟩
    have h : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by exact_mod_cast hx)
    have h' : (x.toNat : ℝ) = x := by exact_mod_cast h
    refine ⟨x.toNat, (mem_hits hN).mpr ?_, h⟩
    rw [h']
    exact ⟨hx',hy⟩
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨hx,hy⟩ := (mem_hits hN).mp hn
    simp only [latticeAbscissae, Set.mem_setOf, Int.cast_natCast]
    exact ⟨⟨Nat.cast_nonneg _,hx⟩,hy⟩

theorem finite_latticeAbscissae (f : ℝ → ℝ) {N : ℝ} (hN : 0 ≤ N) :
    (latticeAbscissae f N).Finite := by
  rw [latticeAbscissae_eq_image f hN]
  exact (hits f N).finite_toSet.image _

theorem ncard_latticeAbscissae (f : ℝ → ℝ) {N : ℝ} (hN : 0 ≤ N) :
    (latticeAbscissae f N).ncard = count f N := by
  rw [latticeAbscissae_eq_image f hN, Set.ncard_image_of_injective _
    (Nat.cast_injective (R := ℤ)), Set.ncard_coe_finset]
  rfl

/-- Theorem 1.1. A single uniform constant works for both regularity classes. -/
theorem theorem_1_1_explicit (B : ℝ) (hB : 1 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ, StrictConvexOn ℝ unitSeg f →
      ((ContDiffOn ℝ 4 f unitSeg ∧ maxJet 4 f ≤ ENNReal.ofReal B) ∨
       (ContDiffOn ℝ 3 f unitSeg ∧ maxJet 3 f ≤ ENNReal.ofReal B ∧
        ∀ x ∈ unitSeg, ∀ y ∈ unitSeg, |jet 3 f x - jet 3 f y| ≤ B * |x-y|)) →
      ∀ N : ℝ, 2 ≤ N → ((latticeAbscissae f N).ncard : ℝ) ≤ C * N ^ (1 / 2 + ε) := by
  obtain ⟨C,hC,h⟩ := theorem_1_1.2 B hB ε hε
  refine ⟨C,hC,?_⟩
  intro f hc hf N hN
  rw [ncard_latticeAbscissae f (by linarith : 0 ≤ N)]
  apply h f _ N hN
  rcases hf with ⟨hd,hm⟩ | ⟨hd,hm,hl⟩
  · exact c4_to_lip ((regular_iff_maxJet (zero_le_one.trans hB)).mpr ⟨hc,hd,hm⟩)
  · exact ⟨(regular_iff_maxJet (zero_le_one.trans hB)).mpr ⟨hc,hd,hm⟩,hl⟩

/-- Theorem 1.2. The supremum and total variation enter as their sum. -/
theorem theorem_1_2_explicit (B : ℝ) (hB : 1 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ, StrictConvexOn ℝ unitSeg f →
      ContDiffOn ℝ 3 f unitSeg →
      maxJet 3 f + eVariationOn (jet 3 f) unitSeg ≤ ENNReal.ofReal B →
      ∀ N : ℝ, 2 ≤ N → ((latticeAbscissae f N).ncard : ℝ) ≤ C * N ^ (1 / 2 + ε) := by
  obtain ⟨C,hC,h⟩ := theorem_1_2 B hB ε hε
  refine ⟨C,hC,?_⟩
  intro f hc hd hv N hN
  rw [ncard_latticeAbscissae f (by linarith : 0 ≤ N)]
  exact h f ((bvHyp_iff_maxJet (zero_le_one.trans hB)).mpr ⟨hc,hd,hv⟩) N hN

end ConvexGraph
