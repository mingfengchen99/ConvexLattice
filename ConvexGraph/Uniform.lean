import ConvexGraph.Completion
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# §4.3  A uniform determinant estimate for multiplication in the adapted basis

The output constant is chosen before the evaluation matrix, the integral
multiplication matrix, the changes of basis and the individual coefficients.
-/

noncomputable section

open Set Matrix

namespace ConvexGraph.Packing

variable {m k v : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
  [Fintype v]

/-- Only the final k columns are scaled. -/
theorem det_scale_right (T : Matrix (m ⊕ k) m ℝ) (C : Matrix (m ⊕ k) k ℝ) (a : ℝ) :
    (fromCols T (a • C)).det = a ^ Fintype.card k * (fromCols T C).det := by
  let Z : Matrix (m ⊕ k) (m ⊕ k) ℝ :=
    fromBlocks (1 : Matrix m m ℝ) 0 0 (a • (1 : Matrix k k ℝ))
  have hz : fromCols T C * Z = fromCols T (a • C) := by
    simp [Z, fromCols_mul_fromBlocks, Matrix.mul_smul]
  rw [← hz, det_mul]
  simp [Z, mul_comm]

omit [DecidableEq k] in
theorem bounded_evaluation (b : ℝ) (I : Finset (Matrix (m ⊕ k) m ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : Matrix m (m ⊕ k) ℝ), (∀ i j, |U i j| ≤ b) →
      ∀ T ∈ I, |(U * T).det| ≤ K := by
  have hc : IsCompact ((Icc (-b) b).matrix : Set (Matrix m (m ⊕ k) ℝ)) :=
    isCompact_Icc.matrix
  have hdet : Continuous (fun p : Matrix m (m ⊕ k) ℝ × Matrix (m ⊕ k) m ℝ =>
      (p.1 * p.2).det) := (continuous_fst.matrix_mul continuous_snd).matrix_det
  obtain ⟨K, hK⟩ := (hc.prod I.finite_toSet.isCompact).exists_bound_of_continuousOn
    hdet.continuousOn
  refine ⟨max 1 K, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro U hu T ht
  have hh := hK (U, T) ⟨fun i j => abs_le.mp (hu i j), ht⟩
  exact le_trans (by simpa only [Real.norm_eq_abs] using hh) (le_max_right 1 K)

theorem compact_completions
    (F : (v → ℝ) × ℝ → Matrix (m ⊕ k) k ℝ) (hc : Continuous F)
    (hi : ∀ x δ, x ≠ 0 → δ ∈ Icc (0 : ℝ) 1 → Function.Injective (F (x, δ)).mulVec) :
    ∃ (μ : ℝ) (I : Finset (Matrix (m ⊕ k) m ℝ)), 0 < μ ∧
      ∀ x : v → ℝ, ‖x‖ = 1 → ∀ δ ∈ Icc (0 : ℝ) 1, ∃ T ∈ I,
        μ ≤ |(fromCols T (F (x, δ))).det| := by
  let S := Metric.sphere (0 : v → ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hs : IsCompact S := (isCompact_sphere _ _).prod isCompact_Icc
  obtain ⟨μ, I, hμ, hI⟩ := uniform_completion hs
    (fun p (T : Matrix (m ⊕ k) m ℝ) => (fromCols T (F p)).det) (by
      intro T
      apply Continuous.continuousOn
      apply Continuous.matrix_det
      apply continuous_matrix
      rintro i (j | j)
      · exact continuous_const
      · exact hc.matrix_elem i j) (by
      rintro ⟨x, δ⟩ ⟨hx, hδ⟩
      have hn : x ≠ 0 := by
        intro hz
        simp [hz] at hx
      exact complete_columns (hi x δ hn hδ))
  exact ⟨μ, I, hμ, fun x hx δ hδ => hI (x, δ) ⟨by simpa using hx, hδ⟩⟩

/-- The coefficient-volume inequality of §4, with no division by a determinant.
The compact parameter δ may equal zero. -/
theorem packing_bound [Nonempty k]
    (F : (v → ℝ) × ℝ → Matrix (m ⊕ k) k ℝ) (hc : Continuous F)
    (hi : ∀ x δ, x ≠ 0 → δ ∈ Icc (0 : ℝ) 1 → Function.Injective (F (x, δ)).mulVec)
    (hs : ∀ a x δ, F (a • x, δ) = (a : ℝ) • F (x, δ)) (b : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (A : Matrix m (m ⊕ k) ℤ) (B : Matrix (m ⊕ k) k ℤ)
        (G : Matrix (m ⊕ k) (m ⊕ k) ℝ) (E : Matrix k k ℝ)
        (c : v → ℝ) (δ : ℝ), δ ∈ Icc (0 : ℝ) 1 →
        A * B = 0 → Function.Surjective (A.map (Int.castRingHom ℚ)).mulVec →
        PrimitiveCols B → G * F (c, δ) = B.map (Int.castRingHom ℝ) * E →
        (∀ i j, |(A.map (Int.castRingHom ℝ) * G) i j| ≤ b) →
        |G.det| * ‖c‖ ^ Fintype.card k ≤ K * |E.det| := by
  obtain ⟨μ, I, hμ, hI⟩ := compact_completions F hc hi
  obtain ⟨M, hM, hm⟩ := bounded_evaluation b I
  refine ⟨M / μ, div_pos hM hμ, ?_⟩
  intro A B G E c δ hδ hAB hA hB hGC hbound
  by_cases h : c = 0
  · rw [h, norm_zero, zero_pow (Fintype.card_pos (α := k)).ne', mul_zero]
    exact mul_nonneg (div_pos hM hμ).le (abs_nonneg _)
  let x := ‖c‖⁻¹ • c
  have hn := norm_pos_iff.mpr h
  have hx : ‖x‖ = 1 := by
    unfold x
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
  have he : F (c, δ) = ‖c‖ • F (x, δ) := by
    rw [← hs]
    simp [x, smul_smul, hn.ne']
  obtain ⟨T, ht, ht'⟩ := hI x hx δ hδ
  have hu := det_comparison hAB hA hB hGC T
  rw [he, det_scale_right, abs_mul, abs_pow, abs_norm] at hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (by positivity))
    (abs_nonneg _)).trans (hu.trans (mul_le_mul_of_nonneg_right (hm _ hbound T ht) (abs_nonneg _)))

end ConvexGraph.Packing
