import ConvexGraph.Coordinates
import ConvexGraph.Volume
import ConvexGraph.Weights

/-!
# §3.2. 适配基的换基矩阵

先把 u,v 缩放到 U,V，然后用二项式定理展开 ((V − U²) / δ)^ℓ U^ν V^r。
展开中取 k 个 V 的项落在 (i−2k,r+k) 行。按第一指数排列，只有 k = 0
能在对角线上出现。
-/

noncomputable section

open Matrix ConvexGraph.Adapted

namespace ConvexGraph.Packing

variable {d : ℕ}

private def reduction (j : Idx d) (k : ℕ) : Idx d :=
  if h : k ≤ j.val.1 / 2 then
    ⟨(j.val.1 - 2*k, j.val.2 + k), by
      have := j.property
      dsimp
      omega⟩
  else j

private theorem reduction_zero (j : Idx d) : reduction j 0 = j := by
  apply Subtype.ext
  simp [reduction]

private def binomialChange (d : ℕ) (δ : ℝ) : Matrix (Idx d) (Idx d) ℝ :=
  Matrix.of fun i j =>
    ∑ k ∈ Finset.range (j.val.1 / 2 + 1),
      if i = reduction j k then
        (δ⁻¹)^(j.val.1 / 2) * (-1)^(j.val.1 / 2 - k) * ((j.val.1 / 2).choose k : ℝ)
      else 0

private theorem binomial_eval (d : ℕ) (δ U V : ℝ) :
    mon d U V ᵥ* binomialChange d δ = adapted d U V ((V-U^2)/δ) := by
  funext j
  simp only [Matrix.vecMul, dotProduct, binomialChange, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [adapted, div_eq_mul_inv, mul_pow, sub_eq_add_neg, add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ j.val.1 / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [Finset.sum_eq_single_of_mem (reduction j k) (Finset.mem_univ _)]
  · rw [if_pos rfl, mon, reduction, dif_pos hk']
    have h : j.val.1 - 2*k = 2 * (j.val.1 / 2 - k) + j.val.1 % 2 := by omega
    dsimp
    rw [h, pow_add, pow_mul, pow_add, neg_eq_neg_one_mul (U^2), mul_pow]
    ring
  intro i _ hne
  rw [if_neg hne, mul_zero]

private theorem binomial_diag (δ : ℝ) (j : Idx d) :
    binomialChange d δ j j = (δ⁻¹)^(j.val.1 / 2) * (-1)^(j.val.1 / 2) := by
  simp only [binomialChange, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp [reduction_zero]
  intro k hk hne
  apply if_neg
  intro heq
  have hk' : k ≤ j.val.1 / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have he := congrArg (fun i : Idx d => i.val.2) heq
  simp only [reduction, dif_pos hk'] at he
  omega

private theorem binomial_det (d : ℕ) (δ : ℝ) :
    (binomialChange d δ).det =
      ∏ j : Idx d, ((δ⁻¹)^(j.val.1 / 2) * (-1)^(j.val.1 / 2)) := by
  letI : LinearOrder (Idx d) :=
    LinearOrder.lift' (fun i : Idx d => toLex i.val)
      (fun _ _ h => Subtype.ext (toLex.injective h))
  have ht : (binomialChange d δ).BlockTriangular id := by
    intro i j hlt
    change toLex j.val < toLex i.val at hlt
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    simp only [binomialChange, Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ j.val.1 / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    apply if_neg
    intro he
    rw [he, reduction, dif_pos hk'] at hlt
    dsimp at hlt
    omega
  rw [det_of_upperTriangular ht]
  exact Finset.prod_congr rfl fun j _ => binomial_diag δ j

private def stretch (d : ℕ) (h q : ℝ) : Matrix (Idx d) (Idx d) ℝ :=
  diagonal (fun j => (h ^ j.val.1 * q ^ j.val.2)⁻¹)

private theorem stretch_eval (d : ℕ) (h q u v : ℝ) :
    mon d u v ᵥ* stretch d h q = mon d (u/h) (v/q) := by
  funext j
  rw [stretch, vecMul_diagonal, mon, mon, div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv]
  ring

private theorem abs_factor {h q P : ℝ} (hh : 0 < h) (hq : 0 < q) (hP : 0 < P) (i r : ℕ) :
    |(h ^ i * q ^ r)⁻¹ * (((P/h)^2)⁻¹ ^ (i/2) * (-1)^(i/2))| =
      (P^i * q^r * (h/P)^(i%2))⁻¹ := by
  have he (a : ℝ) : a^i = (a^(i/2))^2 * a^(i%2) := by
    rw [← pow_mul, ← pow_add, show i/2*2+i%2 = i by omega]
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (h^i * q^r)⁻¹),
    abs_of_pos (by positivity : 0 < ((P/h)^2)⁻¹ ^ (i/2)), abs_pow, abs_neg, abs_one, one_pow,
    mul_one, he h, he P, inv_pow, ← pow_mul (P/h), Nat.mul_comm 2 (i/2), pow_mul,
    div_pow P h (i/2), div_pow h P (i%2)]
  field_simp

/-- §3.2 中从剪切坐标 u,v 的普通基到归一化适配基的换基公式。 -/
theorem exists_adapted_change (d : ℕ) {h q P : ℝ} (hh : 0 < h) (hq : 0 < q) (hP : 0 < P) :
    ∃ G : Matrix (Idx d) (Idx d) ℝ,
      (∀ u v : ℝ, mon d u v ᵥ* G =
        adapted d (u/h) (v/q) ((v/q-(u/h)^2)/((P/h)^2))) ∧
      |G.det| = (volumeFactor d (q*P) (h/P))⁻¹ := by
  refine ⟨stretch d h q * binomialChange d ((P/h)^2), ?_, ?_⟩
  · intro u v
    rw [← vecMul_vecMul, stretch_eval, binomial_eval]
  rw [det_mul, stretch, det_diagonal, binomial_det, ← Finset.prod_mul_distrib, Finset.abs_prod]
  simp_rw [abs_factor hh hq hP]
  rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    sum_x, sum_y, sum_odd, volumeFactor, mul_pow, mul_comm (P ^ wt d)]

end ConvexGraph.Packing
