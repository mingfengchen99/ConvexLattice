import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# §4.1. Selecting independent evaluation rows

The evaluation and multiplication matrices may have different index types.
Fixing the desired type of row indices lets the selected ordinary matrix be
used in a block determinant without ordering its rows or columns.
-/

noncomputable section
namespace ConvexGraph.Packing

open Matrix Module

variable {ι n m k K : Type*} [Field K] [Fintype n] [Fintype m] [Fintype k]

/-- Select exactly m independent rows of the given matrix of rank #m. -/
theorem select_rows_of_rank [Finite ι] {M : Matrix ι n K} (hr : M.rank = Fintype.card m) :
    ∃ f : m ↪ ι, Function.Surjective (M.submatrix f id).mulVec := by
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' K M.row
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have heq : Fintype.card m = Fintype.card κ := by
    rw [← hr, M.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hind]
  let e := Fintype.equivOfCardEq heq
  let f : m ↪ ι := ⟨a ∘ e, ha.comp e.injective⟩
  have hlin : LinearIndependent K (M.submatrix f id).row := hind.comp e e.injective
  refine ⟨f, ?_⟩
  change Function.Surjective (M.submatrix f id).mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi]
  exact hlin.rank_matrix

/-- The kernel is precisely the space of multiples, and the multiplication
map is injective. Rank-nullity now gives the required number of rows. -/
theorem rank_of_ker_eq_range {M : Matrix ι n K} {B : Matrix n k K}
    (hker : LinearMap.ker M.mulVecLin = LinearMap.range B.mulVecLin)
    (hinj : Function.Injective B.mulVec)
    (hcard : Fintype.card n = Fintype.card m + Fintype.card k) :
    M.rank = Fintype.card m := by
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  have hB : Function.Injective B.mulVecLin := hinj
  rw [hker, LinearMap.finrank_range_of_inj hB, finrank_pi, finrank_pi, hcard] at hdim
  exact Nat.add_right_cancel hdim

/-- Rank-free form of the selection lemma, as used for the full evaluation matrix. -/
theorem select_rows_of_ker_eq_range [Finite ι] {M : Matrix ι n K} {B : Matrix n k K}
    (hker : LinearMap.ker M.mulVecLin = LinearMap.range B.mulVecLin)
    (hinj : Function.Injective B.mulVec)
    (hcard : Fintype.card n = Fintype.card m + Fintype.card k) :
    ∃ f : m ↪ ι, Function.Surjective (M.submatrix f id).mulVec :=
  select_rows_of_rank (rank_of_ker_eq_range hker hinj hcard)

/-- A matrix annihilates each column of a parametrization of its kernel. -/
theorem mul_zero_of_ker_eq_range {M : Matrix ι n K} {B : Matrix n k K}
    (hker : LinearMap.ker M.mulVecLin = LinearMap.range B.mulVecLin) : M * B = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← mulVec_mulVec, zero_mulVec]
  change B.mulVecLin v ∈ LinearMap.ker M.mulVecLin
  rw [hker]
  exact ⟨v, rfl⟩

/-- Select rows of an integer evaluation matrix over the rationals. The same
rows still annihilate the multiplication matrix over the integers. -/
theorem select_integer_rows [Finite ι] {M : Matrix ι n ℤ} {B : Matrix n k ℤ}
    (hker : LinearMap.ker (M.map (Int.castRingHom ℚ)).mulVecLin =
      LinearMap.range (B.map (Int.castRingHom ℚ)).mulVecLin)
    (hinj : Function.Injective (B.map (Int.castRingHom ℚ)).mulVec)
    (hcard : Fintype.card n = Fintype.card m + Fintype.card k) :
    ∃ f : m ↪ ι, M.submatrix f id * B = 0 ∧
      Function.Surjective ((M.submatrix f id).map (Int.castRingHom ℚ)).mulVec := by
  obtain ⟨f, hf⟩ := select_rows_of_ker_eq_range hker hinj hcard
  refine ⟨f, ?_, hf⟩
  have h := mul_zero_of_ker_eq_range hker
  rw [← Matrix.map_mul] at h
  ext i j
  have hij := congrArg (fun A => A (f i) j) h
  change (M * B) (f i) j = 0
  simpa using hij

end ConvexGraph.Packing
