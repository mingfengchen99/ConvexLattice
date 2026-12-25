import ConvexGraph.Adapted
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# §4.1. 普通基乘法、模素数满列秩与求值相容性
-/

noncomputable section

open Matrix

namespace ConvexGraph.Adapted

variable {e d : ℕ}

section Ordinary

variable {R : Type*} [CommRing R]

/-- 普通单项式基中的乘法矩阵，对应论文中的 BΦ。 -/
def ordinaryMul (d : ℕ) (ξ : Idx e → R) : Matrix (Idx (e+d)) (Idx d) R :=
  Matrix.of fun r j => ∑ i, if raw i j = r then ξ i else 0

theorem map_ordinaryMul {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ)
    (ξ : Idx e → R) : (ordinaryMul d ξ).map f = ordinaryMul d (f ∘ ξ) := by
  ext r j
  simp only [ordinaryMul, Matrix.map_apply, Matrix.of_apply, map_sum, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

private theorem exists_raw_top {ξ : Idx e → R} (hξ : ξ ≠ 0) :
    ∃ i, ξ i ≠ 0 ∧ ∀ i', ξ i' ≠ 0 → toLex i'.val ≤ toLex i.val := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => ξ i ≠ 0)
    (fun i => toLex i.val) ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  exact ⟨i, (Finset.mem_filter.mp hi).2, fun i' hi' =>
    hmax i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)⟩

private theorem raw_unique {i i' : Idx e} {j j' : Idx d}
    (hi : toLex i'.val ≤ toLex i.val) (hj : toLex j'.val ≤ toLex j.val)
    (h : raw i' j' = raw i j) : i' = i ∧ j' = j := by
  rw [Prod.Lex.toLex_le_toLex'] at hi hj
  have hp := congrArg Subtype.val h
  simp only [raw, Prod.mk.injEq] at hp
  constructor <;> apply Subtype.ext <;> apply Prod.ext <;> omega

/-- 普通基中以非零系数向量相乘是单射。无需假设模 p 后次数保持。 -/
theorem ordinaryMul_injective [IsDomain R] (d : ℕ) {ξ : Idx e → R} (hξ : ξ ≠ 0) :
    Function.Injective (ordinaryMul d ξ).mulVec := by
  intro x y heq
  by_contra hne
  let η := x - y
  have hm : (ordinaryMul d ξ).mulVec η = 0 := by
    rw [show η = x - y from rfl, Matrix.mulVec_sub, heq, sub_self]
  obtain ⟨i, hξi, hi⟩ := exists_raw_top hξ
  obtain ⟨j, hηj, hj⟩ := exists_raw_top (show η ≠ 0 from sub_ne_zero.mpr hne)
  have hc : (ordinaryMul d ξ).mulVec η (raw i j) = ξ i * η j := by
    simp only [Matrix.mulVec, dotProduct, ordinaryMul, Matrix.of_apply]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), if_pos rfl]
      intro i' _ hne'
      split
      · rename_i h
        by_contra h'
        exact hne' (raw_unique (hi _ h') (hj _ hηj) h).1
      · rfl
    intro j' _ hne'
    by_cases h : η j' = 0
    · rw [h, mul_zero]
    apply mul_eq_zero_of_left
    apply Finset.sum_eq_zero
    intro i' _
    split
    · rename_i he
      by_contra h'
      exact hne' (raw_unique (hi _ h') (hj _ h) he).2
    · rfl
  rw [hm, Pi.zero_apply] at hc
  exact mul_ne_zero hξi hηj hc.symm

end Ordinary

/-- 本原性，按系数没有公共素因子表述。 -/
def Primitive (ξ : Idx e → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ i, ¬ (p : ℤ) ∣ ξ i

theorem ordinaryMul_mod_injective (d : ℕ) {ξ : Idx e → ℤ} (h : Primitive ξ)
    (p : ℕ) [Fact p.Prime] :
    Function.Injective ((ordinaryMul d ξ).map (Int.castRingHom (ZMod p))).mulVec := by
  rw [map_ordinaryMul]
  apply ordinaryMul_injective
  obtain ⟨i, hi⟩ := h p (Fact.out : p.Prime)
  intro he
  exact hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun he i))

section Evaluation

variable {R : Type*} [CommRing R]

/-- 普通单项式的求值行。 -/
def mon (d : ℕ) (X Y : R) (i : Idx d) := X ^ i.val.1 * Y ^ i.val.2

/-- 适配单项式的求值行。 -/
def adapted (d : ℕ) (U V z : R) (i : Idx d) :=
  z ^ (i.val.1 / 2) * U ^ (i.val.1 % 2) * V ^ i.val.2

theorem mon_raw (X Y : R) (i : Idx e) (j : Idx d) :
    mon (e+d) X Y (raw i j) = mon e X Y i * mon d X Y j := by
  simp only [mon, raw, pow_add]
  ring

theorem mon_ordinaryMul (ξ : Idx e → R) (d : ℕ) (X Y : R) :
    mon (e+d) X Y ᵥ* ordinaryMul d ξ = (mon e X Y ⬝ᵥ ξ) • mon d X Y := by
  funext j
  simp only [Matrix.vecMul, dotProduct, ordinaryMul, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (raw i j) (Finset.mem_univ _)]
  · rw [if_pos rfl, mon_raw]
    ring
  intro r _ hne
  rw [if_neg hne.symm, mul_zero]

/-- 各行所代表的点都在 Φ = 0 上时，ABΦ = 0。 -/
theorem eval_mul_eq_zero {m : Type*} (X Y : m → R) (ξ : Idx e → R) (d : ℕ)
    (h : ∀ a, mon e (X a) (Y a) ⬝ᵥ ξ = 0) :
    Matrix.of (fun a => mon (e+d) (X a) (Y a)) * ordinaryMul d ξ = 0 := by
  ext a j
  change (mon (e+d) (X a) (Y a) ᵥ* ordinaryMul d ξ) j = 0
  rw [mon_ordinaryMul, h, zero_smul, Pi.zero_apply]

theorem sum_entry (i : Idx e) (j : Idx d) (δ : R) (f : Idx (e+d) → R) :
    (∑ r, f r * entry i j r δ) = f (lead i j) -
       if i.val.1 % 2 = 1 ∧ j.val.1 % 2 = 1 then f (raw i j) * δ else 0 := by
  by_cases h : i.val.1 % 2 = 1 ∧ j.val.1 % 2 = 1
  · have hn : raw i j ≠ lead i j :=
      fun he => (raw_lt_lead i j h).ne (congrArg key he)
    have he (r) : entry i j r δ =
        (if r = lead i j then (1:R) else 0) - (if r = raw i j then δ else 0) := by
      by_cases h' : r = lead i j
      · subst r
        simp [hn.symm]
      simp [entry, h', h.1, h.2]
      split <;> simp
    simp only [he, mul_sub, Finset.sum_sub_distrib, if_pos h]
    simp [mul_ite]
  rw [if_neg h, sub_zero, Finset.sum_eq_single_of_mem (lead i j) (Finset.mem_univ _)]
  · rw [entry_lead, mul_one]
  intro r _ hn
  have ha : ¬(i.val.1 % 2 = 1 ∧ j.val.1 % 2 = 1 ∧ r = raw i j) :=
    fun ht => h ⟨ht.1, ht.2.1⟩
  simp [entry, hn, ha]

/-- 在 U² = V − δz 下逐项验证乘法规则。 -/
theorem adapted_entry (i : Idx e) (j : Idx d) {U V z δ : R} (h : U^2 = V - δ*z) :
    (∑ r, adapted (e+d) U V z r * entry i j r δ) =
      adapted e U V z i * adapted d U V z j := by
  rw [sum_entry]
  by_cases ho : i.val.1 % 2 = 1 ∧ j.val.1 % 2 = 1
  · rw [if_pos ho, lead, dif_pos ho]
    have h₁ : (i.val.1 + j.val.1) / 2 = i.val.1 / 2 + j.val.1 / 2 + 1 := by omega
    have h₂ : (i.val.1 + j.val.1 - 2) / 2 = i.val.1 / 2 + j.val.1 / 2 := by omega
    have h₃ : (i.val.1 + j.val.1) % 2 = 0 := by omega
    have h₄ : (i.val.1 + j.val.1 - 2) % 2 = 0 := by omega
    simp only [adapted, raw, h₁, h₂, h₃, h₄, ho.1, ho.2, pow_one, pow_zero, pow_add]
    linear_combination -(z^(i.val.1/2) * z^(j.val.1/2) * V^i.val.2 * V^j.val.2) * h
  · rw [if_neg ho, sub_zero, lead, dif_neg ho]
    have h₁ : (i.val.1 + j.val.1) / 2 = i.val.1 / 2 + j.val.1 / 2 := by omega
    have h₂ : (i.val.1 + j.val.1) % 2 = i.val.1 % 2 + j.val.1 % 2 := by omega
    simp only [adapted, raw, h₁, h₂, pow_add]
    ring

theorem adapted_mulMatrix (ξ : Idx e → R) (d : ℕ) {U V z δ : R} (h : U^2 = V - δ*z) :
    adapted (e+d) U V z ᵥ* mulMatrix d ξ δ =
      (adapted e U V z ⬝ᵥ ξ) • adapted d U V z := by
  funext j
  simp only [Matrix.vecMul, dotProduct, mulMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ξ i * (∑ r, adapted (e+d) U V z r * entry i j r δ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by rw [adapted_entry i j h]; ring

end Evaluation

end ConvexGraph.Adapted
