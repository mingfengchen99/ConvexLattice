import ConvexGraph.Coordinates
import ConvexGraph.Bezout
import ConvexGraph.Degrees
import ConvexGraph.SelectRows
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# §4.1. 求值核、乘法像与独立行

先对任意无限整环证明求值核的精确描述，最后对整点问题在有理数域选行。
-/

noncomputable section

open Matrix MvPolynomial

namespace ConvexGraph.Packing

open ConvexGraph.Adapted

variable {ι : Type*} {e d : ℕ}

section Domain
variable {R : Type*} [CommRing R] [IsDomain R] [Infinite R]

omit [IsDomain R] [Infinite R] in
/-- 求值列向量在每个点为零，等价于其多项式在这些点上消失。 -/
theorem mem_eval_ker {p : ι → Fin 2 → R} {v : Idx d → R} :
    v ∈ LinearMap.ker (Matrix.of (fun i => mon d (p i 0) (p i 1))).mulVecLin ↔
      ∀ i, eval (p i) (toPoly v) = 0 := by
  simp only [LinearMap.mem_ker, eval_toPoly]
  exact ⟨fun h i => congrFun h i, fun h => _root_.funext h⟩

/-- 由次数有界的消失式可整除性，推出精确核等式。 -/
theorem ker_of_vanishing_dvd
    (p : ι → Fin 2 → R) (ξ : Idx e → R) (d : ℕ)
    (hne : toPoly ξ ≠ 0) (he : (toPoly ξ).totalDegree = e)
    (hv : ∀ i, eval (p i) (toPoly ξ) = 0)
    (hdvd : ∀ G : MvPolynomial (Fin 2) R, G.totalDegree ≤ e + d →
      (∀ i, eval (p i) G = 0) → toPoly ξ ∣ G) :
    LinearMap.ker (Matrix.of (fun i => mon (e+d) (p i 0) (p i 1))).mulVecLin =
      LinearMap.range (ordinaryMul d ξ).mulVecLin := by
  ext v
  rw [mem_eval_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨G, hG⟩ := hdvd (toPoly v) (totalDegree_toPoly v) h
    have hg : G.totalDegree ≤ d := by
      by_cases hg0 : G = 0
      · simp [hg0]
      have hdeg := totalDegree_toPoly v
      rw [hG, totalDegree_mul_of_isDomain hne hg0, he] at hdeg
      exact Nat.le_of_add_le_add_left hdeg
    refine ⟨fun i => coeff (exponent i) G, ?_⟩
    apply toPoly_injective (e+d)
    rw [Matrix.mulVecLin_apply, toPoly_ordinaryMul, toPoly_coeff hg, hG]
  · rintro ⟨w, rfl⟩ i
    rw [Matrix.mulVecLin_apply, toPoly_ordinaryMul, map_mul, hv, zero_mul]

end Domain

theorem map_mon {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ)
    (X Y : ι → R) :
    (Matrix.of (fun i => mon d (X i) (Y i))).map f =
      Matrix.of (fun i => mon d (f (X i)) (f (Y i))) := by
  ext i j
  simp [mon]

/-- 整点求值矩阵的列数及乘法核的列数与纸面的维数记号相符。 -/
theorem card_idx_add (e d : ℕ) :
    Fintype.card (Idx (e+d)) =
      Fintype.card (Fin (dim (e+d) - dim d)) + Fintype.card (Idx d) := by
  rw [Fintype.card_fin, card_idx, card_idx]
  exact (Nat.sub_add_cancel (dim_mono (Nat.le_add_left d e))).symm

theorem select_of_vanishing_dvd [Fintype ι] (e d : ℕ) (ξ : Idx e → ℤ) (X Y : ι → ℤ)
    (hne : toPoly (fun i => (ξ i : ℚ)) ≠ 0)
    (he : (toPoly (fun i => (ξ i : ℚ))).totalDegree = e)
    (hv : ∀ i, mon e (X i : ℚ) (Y i : ℚ) ⬝ᵥ (fun j => (ξ j : ℚ)) = 0)
    (hdvd : ∀ G : MvPolynomial (Fin 2) ℚ, G.totalDegree ≤ e + d →
      (∀ i, eval ![(X i : ℚ), (Y i : ℚ)] G = 0) → toPoly (fun i => (ξ i : ℚ)) ∣ G) :
    ∃ f : Fin (dim (e+d) - dim d) ↪ ι,
      Matrix.of (fun a => mon (e+d) (X (f a)) (Y (f a))) * ordinaryMul d ξ = 0 ∧
      Function.Surjective
        ((Matrix.of (fun a => mon (e+d) (X (f a)) (Y (f a)))).map (Int.castRingHom ℚ)).mulVec := by
  let p := fun i => ![(X i : ℚ), (Y i : ℚ)]
  let ζ := fun i => (ξ i : ℚ)
  have heval (i) : eval (p i) (toPoly ζ) = 0 := by
    rw [eval_toPoly]
    exact hv i
  have hker :
      LinearMap.ker ((Matrix.of (fun i => mon (e+d) (X i) (Y i))).map
        (Int.castRingHom ℚ)).mulVecLin =
        LinearMap.range ((ordinaryMul d ξ).map (Int.castRingHom ℚ)).mulVecLin := by
    rw [map_mon, map_ordinaryMul]
    exact ker_of_vanishing_dvd p ζ d hne he heval hdvd
  have hinj : Function.Injective ((ordinaryMul d ξ).map (Int.castRingHom ℚ)).mulVec := by
    rw [map_ordinaryMul]
    apply ordinaryMul_injective
    intro hz
    change ζ = 0 at hz
    exact hne ((congrArg toPoly hz).trans (toPoly_zero ℚ e))
  exact select_integer_rows hker hinj (card_idx_add e d)

/-- §4.1 对本原因子上的足够多个不同整点选择独立行，并保持整系数乘积为零。 -/
theorem select_eval_rows [Fintype ι] (e d : ℕ) (ξ : Idx e → ℤ) (X Y : ι → ℤ)
    (hirr : Irreducible (toPoly (fun i => (ξ i : ℚ))))
    (he : (toPoly (fun i => (ξ i : ℚ))).totalDegree = e)
    (hinj : Function.Injective X)
    (hv : ∀ i, mon e (X i) (Y i) ⬝ᵥ ξ = 0)
    (hm : e * (e + d) < Fintype.card ι) :
    ∃ f : Fin (dim (e+d) - dim d) ↪ ι,
      Matrix.of (fun a => mon (e+d) (X (f a)) (Y (f a))) * ordinaryMul d ξ = 0 ∧
      Function.Surjective
        ((Matrix.of (fun a => mon (e+d) (X (f a)) (Y (f a)))).map (Int.castRingHom ℚ)).mulVec := by
  have hvQ (i) : mon e (X i : ℚ) (Y i : ℚ) ⬝ᵥ (fun j => (ξ j : ℚ)) = 0 := by
    simpa [dotProduct, mon] using congrArg (Int.castRingHom ℚ) (hv i)
  apply select_of_vanishing_dvd e d ξ X Y hirr.ne_zero he hvQ
  intro G hG hzero
  let p := fun i => ![(X i : ℚ), (Y i : ℚ)]
  have hp : Function.Injective (fun i => p i 0) := by
    intro i j h
    apply hinj
    exact Int.cast_injective (α := ℚ) h
  apply Bezout.dvd_of_many_zeros hp hirr _ hzero
  · rw [he]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left e hG) hm
  · intro i
    rw [eval_toPoly]
    exact hvQ i

end ConvexGraph.Packing
