import ConvexGraph.Monomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# §4.3. 普通系数与二元多项式的对应及乘法换基

只需在整个平面上核对基函数的求值。由多项式的唯一性，换基自动与乘法相容。
-/

noncomputable section

open Matrix MvPolynomial

namespace ConvexGraph.Adapted

variable {e d : ℕ} {R : Type*} [CommRing R]

/-- 由二元指数对转到 mathlib 的多项式指数。 -/
def exponent (i : Idx d) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i.val.1 + Finsupp.single 1 i.val.2

theorem exponent_injective (d : ℕ) : Function.Injective (exponent (d := d)) := by
  intro i j h
  apply Subtype.ext
  apply Prod.ext
  · simpa [exponent] using DFunLike.congr_fun h 0
  · simpa [exponent] using DFunLike.congr_fun h 1

/-- 由有限系数还原普通多项式。 -/
def toPoly (ξ : Idx d → R) : MvPolynomial (Fin 2) R :=
  ∑ i, monomial (exponent i) (ξ i)

theorem coeff_toPoly (ξ : Idx d → R) (i : Idx d) :
    coeff (exponent i) (toPoly ξ) = ξ i := by
  simp [toPoly, coeff_sum, coeff_monomial, (exponent_injective d).eq_iff]

theorem toPoly_injective (d : ℕ) :
    Function.Injective (toPoly (d := d) (R := R)) := by
  intro ξ η h
  funext i
  rw [← coeff_toPoly ξ i, ← coeff_toPoly η i, h]

theorem eval_toPoly (ξ : Idx d → R) (x : Fin 2 → R) :
    eval x (toPoly ξ) = mon d (x 0) (x 1) ⬝ᵥ ξ := by
  simp only [toPoly, map_sum, dotProduct, mon]
  apply Finset.sum_congr rfl
  intro i _
  rw [exponent, monomial_add_single, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, eval_C, eval_X]
  ring

theorem totalDegree_bivar (p : MvPolynomial (Fin 2) R) :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m 0 + m 1 ≤ d := by
  rw [totalDegree, Finset.sup_le_iff]
  apply forall_congr'
  intro m
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

theorem totalDegree_toPoly (ξ : Idx d → R) :
    (toPoly ξ).totalDegree ≤ d := by
  rw [totalDegree_bivar]
  intro m hm
  rw [mem_support_iff, toPoly, coeff_sum] at hm
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_monomial] at hi
  by_cases h : exponent i = m
  · rw [← h]
    simpa [exponent] using i.property
  · exact False.elim (hi (if_neg h))

theorem toPoly_coeff {p : MvPolynomial (Fin 2) R} (h : p.totalDegree ≤ d) :
    toPoly (fun i : Idx d => coeff (exponent i) p) = p := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m 0 + m 1 ≤ d
  · let i : Idx d := ⟨(m 0, m 1), hm⟩
    have he : m = exponent i := by
      ext k
      fin_cases k <;> simp [exponent, i]
    rw [he, coeff_toPoly]
  · have hz {q : MvPolynomial (Fin 2) R} (hq : q.totalDegree ≤ d) : coeff m q = 0 := by
      by_contra hn
      exact hm ((totalDegree_bivar q).mp hq m (mem_support_iff.mpr hn))
    rw [hz (totalDegree_toPoly _), hz h]

/-- 有限系数向量与次数有界的二元多项式之间的线性等价。 -/
def degreeEquiv (R : Type*) [CommRing R] (d : ℕ) :
    (Idx d → R) ≃ₗ[R] ↥(restrictTotalDegree (Fin 2) R d) :=
  LinearEquiv.symm
    { toFun := fun p i => coeff (exponent i) p.val
      invFun := fun ξ => ⟨toPoly ξ, (mem_restrictTotalDegree _ _ _).mpr (totalDegree_toPoly ξ)⟩
      left_inv := fun p =>
        Subtype.ext (toPoly_coeff ((mem_restrictTotalDegree _ _ _).mp p.property))
      right_inv := fun ξ => _root_.funext (coeff_toPoly ξ)
      map_add' := fun p q => _root_.funext fun _ => coeff_add _ p.val q.val
      map_smul' := fun a p => _root_.funext fun _ => coeff_smul _ a p.val }

theorem degreeEquiv_apply (ξ : Idx d → R) : (degreeEquiv R d ξ).val = toPoly ξ := rfl

theorem finrank_degree (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K ↥(restrictTotalDegree (Fin 2) K d) = Fintype.card (Idx d) := by
  rw [← (degreeEquiv K d).finrank_eq, Module.finrank_pi]

@[simp] theorem toPoly_zero (R : Type*) [CommRing R] (d : ℕ) :
    toPoly (0 : Idx d → R) = 0 := by
  rw [← degreeEquiv_apply, map_zero]
  rfl

section InfiniteDomain

variable [IsDomain R] [Infinite R]

theorem toPoly_ordinaryMul (ξ : Idx e → R) (η : Idx d → R) :
    toPoly (ordinaryMul d ξ *ᵥ η) = toPoly ξ * toPoly η := by
  apply MvPolynomial.funext
  intro x
  rw [map_mul, eval_toPoly, eval_toPoly, eval_toPoly, dotProduct_mulVec, mon_ordinaryMul,
    smul_dotProduct, smul_eq_mul]

theorem coeff_eq_of_eval_eq {ξ η : Idx d → R}
    (h : ∀ X Y : R, mon d X Y ⬝ᵥ ξ = mon d X Y ⬝ᵥ η) : ξ = η := by
  apply toPoly_injective d
  apply MvPolynomial.funext
  intro x
  rw [eval_toPoly, eval_toPoly, h]

theorem matrix_eq_of_eval_eq {ι : Type*} {M N : Matrix (Idx d) ι R}
    (h : ∀ X Y : R, mon d X Y ᵥ* M = mon d X Y ᵥ* N) : M = N := by
  ext i j
  have hc : M.col j = N.col j :=
    coeff_eq_of_eval_eq (fun X Y => congrFun (h X Y) j)
  exact congrFun hc i

/-- 若三组坐标变换保持全平面的求值，乘法换基方程即成立。 -/
theorem change_basis_mul
    (U V z : R → R → R) (δ : R)
    (hrel : ∀ X Y, U X Y ^ 2 = V X Y - δ * z X Y)
    (Gj : Matrix (Idx (e+d)) (Idx (e+d)) R)
    (Ge : Matrix (Idx e) (Idx e) R) (Gd : Matrix (Idx d) (Idx d) R)
    (hj : ∀ X Y, mon (e+d) X Y ᵥ* Gj = adapted (e+d) (U X Y) (V X Y) (z X Y))
    (he : ∀ X Y, mon e X Y ᵥ* Ge = adapted e (U X Y) (V X Y) (z X Y))
    (hd : ∀ X Y, mon d X Y ᵥ* Gd = adapted d (U X Y) (V X Y) (z X Y))
    (ξ : Idx e → R) :
    Gj * mulMatrix d ξ δ = ordinaryMul d (Ge *ᵥ ξ) * Gd := by
  apply matrix_eq_of_eval_eq
  intro X Y
  rw [← vecMul_vecMul, ← vecMul_vecMul, hj, adapted_mulMatrix ξ d (hrel X Y),
    mon_ordinaryMul, smul_vecMul, hd, dotProduct_mulVec, he]

end InfiniteDomain

end ConvexGraph.Adapted
