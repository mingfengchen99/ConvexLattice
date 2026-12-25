import ConvexGraph.Uniform
import ConvexGraph.Monomial
import ConvexGraph.Degrees

/-!
# §4  Coefficient packing for actual bivariate multiplication matrices
-/

noncomputable section

open Set Matrix
open ConvexGraph.Adapted

namespace ConvexGraph.Packing

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

omit [Fintype m] [Fintype n] in
theorem injective_reindex {R : Type*} [CommRing R] {B : Matrix n k R}
    (w : m ≃ n) (hb : Function.Injective B.mulVec) :
    Function.Injective (B.submatrix w id).mulVec := by
  intro x y he
  apply hb
  funext i
  obtain ⟨j, rfl⟩ := w.surjective i
  exact congrFun he j

omit [Fintype k] in
theorem surjective_reindex {R : Type*} [CommRing R] {A : Matrix k n R}
    (w : m ≃ n) (ha : Function.Surjective A.mulVec) :
    Function.Surjective (A.submatrix id w).mulVec := by
  intro y
  obtain ⟨x, rfl⟩ := ha y
  refine ⟨x ∘ w, ?_⟩
  rw [submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- Number of independent conditions imposed by a degree-e curve in degree e+d. -/
abbrev Rows (e d : ℕ) := Fin (dim (e+d) - dim d)

theorem card_idx_dim (d : ℕ) : Fintype.card (Idx d) = dim d := card_idx d

def indexSplit (e d : ℕ) : Rows e d ⊕ Idx d ≃ Idx (e+d) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Rows, Fintype.card_fin, card_idx_dim]
    exact Nat.sub_add_cancel (dim_mono (Nat.le_add_left _ _)))

/-- The arithmetic and compactness estimates now apply to the specific
multiplication law U² = V − δz. The inputs G and E act in degrees e+d and d. -/
theorem adapted_packing (e d : ℕ) (b : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (A : Matrix (Rows e d) (Idx (e+d)) ℤ) (φ : Idx e → ℤ)
        (G : Matrix (Idx (e+d)) (Idx (e+d)) ℝ) (E : Matrix (Idx d) (Idx d) ℝ)
        (c : Idx e → ℝ) (δ : ℝ), δ ∈ Icc (0 : ℝ) 1 →
        A * ordinaryMul d φ = 0 →
        Function.Surjective (A.map (Int.castRingHom ℚ)).mulVec →
        Primitive φ →
        G * mulMatrix d c δ = (ordinaryMul d φ).map (Int.castRingHom ℝ) * E →
        (∀ i j, |(A.map (Int.castRingHom ℝ) * G) i j| ≤ b) →
        |G.det| * ‖c‖ ^ dim d ≤ K * |E.det| := by
  let w := indexSplit e d
  let F := fun p : (Idx e → ℝ) × ℝ => (mulMatrix d p.1 p.2).submatrix w id
  haveI : Nonempty (Idx d) := Fintype.card_pos_iff.mp
    (by rw [card_idx_dim]; exact dim_pos d)
  have hc : Continuous F := (continuous_mulMatrix e d).matrix_submatrix w id
  obtain ⟨K, hK, h⟩ := packing_bound F hc
    (fun x δ hx _ => injective_reindex w (mulMatrix_injective d hx δ))
    (by intro a x δ; unfold F; rw [mulMatrix_smul]; rfl) b
  refine ⟨K, hK, ?_⟩
  intro A φ G E c δ hδ hAB hA hφ hGC hu
  let B := ordinaryMul d φ
  have h0 : A.submatrix id w * B.submatrix w id = 0 := by
    rw [submatrix_mul_equiv, submatrix_id_id]
    exact hAB
  have hp : PrimitiveCols (B.submatrix w id) := by
    intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    rw [← submatrix_map]
    exact injective_reindex w (ordinaryMul_mod_injective d hφ p)
  have hc' : G.submatrix w w * F (c,δ) =
      (B.submatrix w id).map (Int.castRingHom ℝ) * E := by
    unfold F B
    rw [submatrix_mul_equiv, hGC, ← submatrix_map,
      submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
  have hbound : ∀ i j, |((A.submatrix id w).map (Int.castRingHom ℝ) *
      G.submatrix w w) i j| ≤ b := by
    intro i j
    rw [← submatrix_map, submatrix_mul_equiv]
    exact hu i (w j)
  have ht := h _ _ _ E c δ hδ h0 (by rw [← submatrix_map]; exact surjective_reindex w hA)
    hp hc' hbound
  rwa [det_submatrix_equiv_self, card_idx_dim] at ht

end ConvexGraph.Packing
