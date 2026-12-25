import ConvexGraph

#print ConvexGraph.latticeAbscissae
#print ConvexGraph.maxJet
#check ConvexGraph.theorem_1_1_explicit
#check ConvexGraph.theorem_1_2_explicit
#check ConvexGraph.lemma_5_1
#check ConvexGraph.Packing.lemma_4_1_coefficients
#check ConvexGraph.theorem_9_1_explicit
#check ConvexGraph.proposition_8_1

/- Restate all four results using mathlib notation for the hypotheses,
   the interval, and the set of integer coordinates. The types below
   intentionally do not refer to project definitions. -/
open scoped ContDiff

-- The two alternatives in Theorem 1.1 share the same constant.
example (B : ℝ) (hB : 1 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ,
      StrictConvexOn ℝ (Set.Icc 0 1) f →
      ((ContDiffOn ℝ 4 f (Set.Icc 0 1) ∧
        ∀ r : ℕ, r ≤ 4 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDerivWithin r f (Set.Icc 0 1) t| ≤ B) ∨
       (ContDiffOn ℝ 3 f (Set.Icc 0 1) ∧
        (∀ r : ℕ, r ≤ 3 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDerivWithin r f (Set.Icc 0 1) t| ≤ B) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDerivWithin 3 f (Set.Icc 0 1) x -
            iteratedDerivWithin 3 f (Set.Icc 0 1) y| ≤ B * |x - y|)) →
      ∀ N : ℝ, 2 ≤ N →
        ({x : ℤ | (x : ℝ) ∈ Set.Icc 0 N ∧ ∃ y : ℤ, N * f (x / N) = (y : ℝ)}.ncard : ℝ)
          ≤ C * N ^ (1 / 2 + ε) := by
  obtain ⟨C,hC,h⟩ := ConvexGraph.theorem_1_1_explicit B hB ε hε
  refine ⟨C,hC,?_⟩
  intro f hc hreg
  apply h f hc
  rcases hreg with ⟨hd,hj⟩ | ⟨hd,hj,hl⟩
  · have hm := (ConvexGraph.regular_iff_maxJet (k := 4) (f := f)
      (zero_le_one.trans hB)).mp ⟨hc,hd,hj⟩
    exact Or.inl ⟨hd,hm.2.2⟩
  · have hm := (ConvexGraph.regular_iff_maxJet (k := 3) (f := f)
      (zero_le_one.trans hB)).mp ⟨hc,hd,hj⟩
    exact Or.inr ⟨hd,hm.2.2,hl⟩

-- Theorem 1.2 bounds the sum of the supremum and total variation.
example (B : ℝ) (hB : 1 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ,
      StrictConvexOn ℝ (Set.Icc 0 1) f →
      ContDiffOn ℝ 3 f (Set.Icc 0 1) →
      (⨆ r : Fin 4, ⨆ t : ↥(Set.Icc (0 : ℝ) 1),
          ENNReal.ofReal |iteratedDerivWithin r.val f (Set.Icc 0 1) t.val|) +
        eVariationOn (iteratedDerivWithin 3 f (Set.Icc 0 1)) (Set.Icc 0 1) ≤ ENNReal.ofReal B →
      ∀ N : ℝ, 2 ≤ N →
        ({x : ℤ | (x : ℝ) ∈ Set.Icc 0 N ∧ ∃ y : ℤ, N * f (x / N) = (y : ℝ)}.ncard : ℝ)
          ≤ C * N ^ (1 / 2 + ε) :=
  ConvexGraph.theorem_1_2_explicit B hB ε hε

-- Theorem 9.1 assumes only a C³ bound in addition to strict convexity.
example (B : ℝ) (hB : 1 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ,
      StrictConvexOn ℝ (Set.Icc 0 1) f →
      ContDiffOn ℝ 3 f (Set.Icc 0 1) →
      (∀ r : ℕ, r ≤ 3 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin r f (Set.Icc 0 1) t| ≤ B) →
      ∀ N : ℝ, 2 ≤ N →
        ({x : ℤ | (x : ℝ) ∈ Set.Icc 0 N ∧ ∃ y : ℤ, N * f (x / N) = (y : ℝ)}.ncard : ℝ)
          ≤ C * N ^ (4 / 7 + ε) := by
  obtain ⟨C,hC,h⟩ := ConvexGraph.theorem_9_1_explicit B hB ε hε
  refine ⟨C,hC,?_⟩
  intro f hc hd hj
  have hm := (ConvexGraph.regular_iff_maxJet (k := 3) (f := f)
    (zero_le_one.trans hB)).mp ⟨hc,hd,hj⟩
  exact h f hc hd hm.2.2

-- Proposition 8.1 fixes the curve and the constant before varying the square.
example :
    ∃ f : ℝ → ℝ, StrictConvexOn ℝ (Set.Icc 0 1) f ∧ ContDiffOn ℝ ∞ f (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < iteratedDerivWithin 2 f (Set.Icc 0 1) t) ∧
      (∀ r : ℕ, r ≤ 4 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin r f (Set.Icc 0 1) t| ≤ 1) ∧
      ∃ c : ℝ, 0 < c ∧
        {n : ℕ | IsSquare n ∧ 1 < Real.log (n : ℝ) ∧
          c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ)) ≤
            ({x : ℤ | (x : ℝ) ∈ Set.Icc 0 (n : ℝ) ∧
              ∃ y : ℤ, (n : ℝ) * f ((x : ℝ) / (n : ℝ)) = (y : ℝ)}.ncard : ℝ)}.Infinite := by
  obtain ⟨f,hc,hd,hp,hm,h⟩ := ConvexGraph.proposition_8_1
  have h4 : ContDiffOn ℝ 4 f (Set.Icc 0 1) := contDiffOn_infty.mp hd 4
  exact ⟨f,hc,hd,hp,((ConvexGraph.regular_iff_maxJet (k := 4) (f := f)
    zero_le_one).mpr ⟨hc,h4,hm⟩).2.2,h⟩
