import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals

/-!
# §4.3. 适配基乘法与退化极限

次数至多 d 的指标 (i,r) 表示 z^(i/2) U^(i%2) V^r，按 U² = V − δz 约化。
首项由字典序 (2r+i%2, i/2) 选出。此顺序下，乘积的最高项系数与 δ 无关。
-/

noncomputable section

namespace ConvexGraph.Adapted

/-- 以普通单项式的指数为指标。 -/
def Idx (d : ℕ) := {a : ℕ × ℕ // a.1 + a.2 ≤ d}
  deriving DecidableEq

variable {e d : ℕ}

/-- 先按总次数，再按第一个指数枚举。 -/
def idxEquiv (d : ℕ) : Idx d ≃ Σ n : Fin (d + 1), Fin (n.val + 1) where
  toFun x := ⟨⟨x.val.1 + x.val.2, Nat.lt_succ_of_le x.property⟩,
    ⟨x.val.1, by simp only; omega⟩⟩
  invFun x := ⟨(x.2.val, x.1.val - x.2.val), by
    have := x.2.isLt
    have := x.1.isLt
    simp only
    omega⟩
  left_inv x := by
    apply Subtype.ext
    dsimp
    simp
  right_inv x := by
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := x
    dsimp at hj ⊢
    have h : j + (i - j) = i := by omega
    apply Sigma.ext
    · exact Fin.ext h
    · exact Fin.heq_ext_iff (by dsimp; omega) |>.mpr rfl

instance (d : ℕ) : Fintype (Idx d) := Fintype.ofEquiv _ (idxEquiv d).symm

theorem card_idx (d : ℕ) : Fintype.card (Idx d) = (d + 1) * (d + 2) / 2 := by
  rw [Fintype.card_congr (idxEquiv d), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1)]
  have h : (∑ i ∈ Finset.range (d + 1), (i + 1)) = ∑ i ∈ Finset.range (d + 2), i := by
    simpa using (Finset.sum_range_succ' (fun i : ℕ => i) (d + 1)).symm
  rw [h]
  rw [Finset.sum_range_id]
  simp [Nat.mul_comm]

example : Fintype.card (Idx (2+1)) = 10 ∧ Fintype.card (Idx 1) = 3 := by
  rw [card_idx, card_idx]
  decide

/-- 相乘时尚未做 U² 约化的指数。 -/
def raw (i : Idx e) (j : Idx d) : Idx (e+d) :=
  ⟨(i.val.1 + j.val.1, i.val.2 + j.val.2), by
    have hi := i.property
    have hj := j.property
    dsimp
    omega⟩

/-- 两个 U 指数均为 1 时，最高项来自 V，另一项来自 −δz。 -/
def lead (i : Idx e) (j : Idx d) : Idx (e+d) :=
  if h : i.val.1 % 2 = 1 ∧ j.val.1 % 2 = 1 then
    ⟨(i.val.1 + j.val.1 - 2, i.val.2 + j.val.2 + 1), by
      have hi := i.property
      have hj := j.property
      dsimp
      omega⟩
  else raw i j

def key (i : Idx e) : ℕ ×ₗ ℕ := toLex (2 * i.val.2 + i.val.1 % 2, i.val.1 / 2)

theorem key_lead (i : Idx e) (j : Idx d) :
    key (lead i j) = toLex ((2*i.val.2+i.val.1%2) + (2*j.val.2+j.val.1%2),
      i.val.1/2 + j.val.1/2) := by
  unfold lead
  split <;> apply congrArg (toLex : ℕ × ℕ ≃ _) <;>
    apply Prod.ext <;> dsimp [raw] <;> omega

theorem raw_lt_lead (i : Idx e) (j : Idx d)
    (h : i.val.1 % 2 = 1 ∧ j.val.1 % 2 = 1) : key (raw i j) < key (lead i j) := by
  rw [key_lead, key, Prod.Lex.toLex_lt_toLex]
  left
  dsimp [raw]
  omega

private theorem eq_of_le_le {i i' : Idx e} {j j' : Idx d}
    (hi : key i' ≤ key i) (hj : key j' ≤ key j)
    (hle : key (lead i j) ≤ key (lead i' j')) : i' = i ∧ j' = j := by
  rw [key_lead, key_lead, Prod.Lex.toLex_le_toLex'] at hle
  simp only [key, Prod.Lex.toLex_le_toLex'] at hi hj
  dsimp at hle
  constructor <;> apply Subtype.ext <;> apply Prod.ext <;> omega


section Ring
variable {R : Type*} [CommRing R]

/-- 单项式乘积在指定行上的系数。 -/
def entry (i : Idx e) (j : Idx d) (r : Idx (e+d)) (δ : R) : R :=
  if r = lead i j then 1
  else if i.val.1 % 2 = 1 ∧ j.val.1 % 2 = 1 ∧ r = raw i j then -δ
  else 0

@[simp] theorem entry_lead (i : Idx e) (j : Idx d) (δ : R) :
    entry i j (lead i j) δ = 1 := if_pos rfl

theorem entry_ne_zero_key {i : Idx e} {j : Idx d} {r : Idx (e+d)} {δ : R}
    (h : entry i j r δ ≠ 0) : key r ≤ key (lead i j) := by
  unfold entry at h
  split at h
  · exact le_of_eq (congrArg key ‹r = lead i j›)
  split at h
  · rename_i hodd
    rw [hodd.2.2]
    exact (raw_lt_lead i j ⟨hodd.1, hodd.2.1⟩).le
  exact False.elim (h rfl)

/-- 适配基下的乘法矩阵。行次数至多 e+d，列次数至多 d。 -/
def mulMatrix {e : ℕ} (d : ℕ) (ξ : Idx e → R) (δ : R) :
    Matrix (Idx (e+d)) (Idx d) R :=
  Matrix.of fun r j => ∑ i, ξ i * entry i j r δ

theorem mulMatrix_smul (d : ℕ) (ξ : Idx e → R) (δ a : R) :
    mulMatrix d (a • ξ) δ = a • mulMatrix d ξ δ := by
  ext r j
  simp only [mulMatrix, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

theorem exists_top {ξ : Idx e → R} (hξ : ξ ≠ 0) :
    ∃ i, ξ i ≠ 0 ∧ ∀ i', ξ i' ≠ 0 → key i' ≤ key i := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => ξ i ≠ 0)
    key ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  exact ⟨i, (Finset.mem_filter.mp hi).2, fun i' hi' =>
    hmax i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)⟩

/-- 乘积的最高项系数。该恒等式对任意 δ 都成立。 -/
theorem mulVec_lead (ξ : Idx e → R) (η : Idx d → R) (δ : R)
    {i : Idx e} {j : Idx d}
    (hi : ∀ i', ξ i' ≠ 0 → key i' ≤ key i)
    (hj : ∀ j', η j' ≠ 0 → key j' ≤ key j)
    (hη : η j ≠ 0) :
    (mulMatrix d ξ δ).mulVec η (lead i j) = ξ i * η j := by
  classical
  simp only [Matrix.mulVec, dotProduct, mulMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), entry_lead, mul_one]
    intro i' _ hne
    by_cases h : ξ i' = 0
    · rw [h, zero_mul]
    have hz : entry i' j (lead i j) δ = 0 := by
      by_contra hn
      exact hne (eq_of_le_le (hi _ h) (hj _ hη) (entry_ne_zero_key hn)).1
    rw [hz, mul_zero]
  intro j' _ hne
  by_cases h : η j' = 0
  · rw [h, mul_zero]
  suffices h0 : ∑ i', ξ i' * entry i' j' (lead i j) δ = 0 by rw [h0, zero_mul]
  apply Finset.sum_eq_zero
  intro i' _
  by_cases h' : ξ i' = 0
  · rw [h', zero_mul]
  have hz : entry i' j' (lead i j) δ = 0 := by
    by_contra hn
    exact hne (eq_of_le_le (hi _ h') (hj _ h) (entry_ne_zero_key hn)).2
  rw [hz, mul_zero]

theorem mulMatrix_injective [IsDomain R] (d : ℕ) {ξ : Idx e → R} (hξ : ξ ≠ 0) (δ : R) :
    Function.Injective (mulMatrix d ξ δ).mulVec := by
  intro x y heq
  by_contra hne
  have hm : (mulMatrix d ξ δ).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  obtain ⟨i, hξi, hi⟩ := exists_top hξ
  obtain ⟨j, hηj, hj⟩ := exists_top (sub_ne_zero.mpr hne)
  have hc := mulVec_lead ξ (x - y) δ hi hj hηj
  rw [hm, Pi.zero_apply] at hc
  exact mul_ne_zero hξi hηj hc.symm

theorem mulMatrix_linearIndependent [IsDomain R] (d : ℕ) {ξ : Idx e → R} (hξ : ξ ≠ 0) (δ : R) :
    LinearIndependent R (mulMatrix d ξ δ).col :=
  Matrix.mulVec_injective_iff.mp (mulMatrix_injective d hξ δ)

end Ring

theorem continuous_mulMatrix (e d : ℕ) :
    Continuous (fun p : (Idx e → ℝ) × ℝ => mulMatrix d p.1 p.2) := by
  apply continuous_matrix
  intro r j
  simp only [mulMatrix, Matrix.of_apply]
  apply continuous_finsetSum
  intro i _
  refine ((continuous_apply i).comp continuous_fst).mul ?_
  unfold entry
  split
  · exact continuous_const
  split
  · exact continuous_snd.neg
  exact continuous_const

end ConvexGraph.Adapted
