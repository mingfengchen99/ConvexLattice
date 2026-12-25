import ConvexGraph.Coordinates
import ConvexGraph.Degrees
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# §3.4 与 §4.1 · 有限点上的 Bézout 界

只处理横坐标互异的有理点。在高次数空间上用一元插值证明求值满射。
若不可约多项式 F 不整除 G，则 Fu + Gv 的核由 (−Gq, Fq) 生成。
维数比较给出公共零点个数的上界，再回到论文指定的次数计算求值秩。
-/

noncomputable section
namespace ConvexGraph.Bezout

open MvPolynomial Module Packing

abbrev Biv := MvPolynomial (Fin 2) ℚ
abbrev P (d : ℕ) := ↥(restrictTotalDegree (Fin 2) ℚ d)

variable {ι : Type*} {p : ι → Fin 2 → ℚ} {F G : Biv} {e g d t : ℕ}

/-- 给定有理点列的求值映射。 -/
def ev (p : ι → Fin 2 → ℚ) (d : ℕ) : P d →ₗ[ℚ] (ι → ℚ) where
  toFun f i := eval (p i) f.val
  map_add' f g := by funext i; exact map_add (eval (p i)) f.val g.val
  map_smul' c f := by
    funext i
    change eval (p i) (c • f.val) = c * eval (p i) f.val
    rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]

/-- 有限次数空间之间的乘法，无需选择基。 -/
def times (F : Biv) (d t : ℕ) (h : F.totalDegree + d ≤ t) : P d →ₗ[ℚ] P t where
  toFun u := ⟨F * u.val, (mem_restrictTotalDegree _ _ _).mpr <|
    (totalDegree_mul _ _).trans ((Nat.add_le_add_left
      ((mem_restrictTotalDegree _ _ _).mp u.property) _).trans h)⟩
  map_add' u v := Subtype.ext (mul_add F u.val v.val)
  map_smul' c u := Subtype.ext (mul_smul_comm c F u.val)

theorem times_injective (hF : F ≠ 0) (h : F.totalDegree + d ≤ t) :
    Function.Injective (times F d t h) := by
  intro u v huv
  exact Subtype.ext (mul_left_cancel₀ hF (congrArg Subtype.val huv))

private theorem bound_quotient (hF : F ≠ 0) {q : Biv}
    (h : (F * q).totalDegree ≤ F.totalDegree + d) : q.totalDegree ≤ d := by
  by_cases hq : q = 0
  · simp [hq]
  rw [totalDegree_mul_of_isDomain hF hq] at h
  exact Nat.le_of_add_le_add_left h

section Interpolation

variable [Fintype ι] [DecidableEq ι]

private def lagrange (p : ι → Fin 2 → ℚ) (i : ι) : Biv :=
  ∏ j ∈ Finset.univ.erase i, C ((p i 0 - p j 0)⁻¹) * (X 0 - C (p j 0))

private theorem degree_lagrange (p : ι → Fin 2 → ℚ) (i : ι) :
    (lagrange p i).totalDegree ≤ Fintype.card ι - 1 := by
  unfold lagrange
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
      apply Finset.sum_le_sum
      intro j _
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
    _ = _ := by simp

private theorem eval_lagrange (hp : Function.Injective (fun i => p i 0)) (i j : ι) :
    eval (p j) (lagrange p i) = if i = j then 1 else 0 := by
  unfold lagrange
  rw [map_prod]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro k hk
    have hne : p i 0 ≠ p k 0 := fun he => (Finset.mem_erase.mp hk).1 (hp he).symm
    rw [map_mul, eval_C, map_sub, eval_X, eval_C, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
  · rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩)
    simp

end Interpolation

/-- 只需第一坐标互异，次数 ≥ 点数 − 1 时已经满射。 -/
theorem ev_surjective [Fintype ι] (hp : Function.Injective (fun i => p i 0))
    (ht : Fintype.card ι - 1 ≤ t) : Function.Surjective (ev p t) := by
  classical
  intro y
  let f : Biv := ∑ i, C (y i) * lagrange p i
  have hf : f.totalDegree ≤ t := by
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (degree_lagrange p i).trans ht
  refine ⟨⟨f, (mem_restrictTotalDegree _ _ _).mpr hf⟩, ?_⟩
  funext j
  change eval (p j) f = y j
  simp [f, eval_lagrange hp]

private theorem dim_identity (e g r : ℕ) :
    dim (e + g + r) + dim r = dim (g + r) + dim (e + r) + e * g := by
  have ha := two_mul_dim (e + g + r)
  have hb := two_mul_dim r
  have hc := two_mul_dim (g + r)
  have hd := two_mul_dim (e + r)
  linarith only [ha, hb, hc, hd]

theorem rank_P (d : ℕ) : finrank ℚ (P d) = dim d := by
  exact (Adapted.finrank_degree ℚ d).trans (Adapted.card_idx d)

/-- 有限点版本的 Bézout 界。借助第一坐标互异得到插值满射。 -/
theorem card_le_degree_product [Fintype ι]
    (hp : Function.Injective (fun i => p i 0)) (hF : Irreducible F)
    (hf : ∀ i, eval (p i) F = 0) (hg : ∀ i, eval (p i) G = 0)
    (hnd : ¬ F ∣ G) :
    Fintype.card ι ≤ F.totalDegree * G.totalDegree := by
  let e := F.totalDegree
  let g := G.totalDegree
  let r := Fintype.card ι
  let t := e + g + r
  let L : (P (g+r) × P (e+r)) →ₗ[ℚ] P t :=
    (times F (g+r) t (by unfold t e; omega)).coprod
      (times G (e+r) t (by unfold t g; omega))
  let S : P r →ₗ[ℚ] (P (g+r) × P (e+r)) :=
    (-(times G r (g+r) le_rfl)).prod (times F r (e+r) le_rfl)
  have hrange : L.range ≤ (ev p t).ker := by
    rintro _ ⟨⟨u,v⟩, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    change eval (p i) (F * u.val + G * v.val) = 0
    rw [map_add, map_mul, map_mul, hf, hg, zero_mul, zero_mul, zero_add]
  have hker : L.ker ≤ S.range := by
    rintro ⟨u,v⟩ huv
    have hu : F * u.val + G * v.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp huv)
    have hdvd : F ∣ G * v.val := by
      exact ⟨-u.val, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hu)⟩
    obtain ⟨q, hq⟩ := (hF.prime.dvd_or_dvd hdvd).resolve_left hnd
    have hdeg : q.totalDegree ≤ r := by
      apply bound_quotient hF.ne_zero
      rw [← hq]
      exact (mem_restrictTotalDegree _ _ _).mp v.property
    refine ⟨⟨q, (mem_restrictTotalDegree _ _ _).mpr hdeg⟩, Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      change -(G * q) = u.val
      apply mul_left_cancel₀ hF.ne_zero
      rw [(add_eq_zero_iff_eq_neg.mp hu), hq]
      ring
    · exact Subtype.ext hq.symm
  have hr := Submodule.finrank_mono hrange
  have hk := (Submodule.finrank_mono hker).trans S.finrank_range_le
  have hL := L.finrank_range_add_finrank_ker
  have hE := (ev p t).finrank_range_add_finrank_ker
  have hs : Function.Surjective (ev p t) := ev_surjective hp (by unfold t r; omega)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, rank_P] at hE
  rw [Module.finrank_prod, rank_P, rank_P] at hL
  rw [rank_P] at hk
  have heq : dim t + dim r = dim (g+r) + dim (e+r) + e * g := dim_identity e g r
  change Fintype.card ι ≤ e * g
  omega

/-- 共同零点多于次数之积时，F 必整除 G。 -/
theorem dvd_of_many_zeros [Fintype ι]
    (hp : Function.Injective (fun i => p i 0)) (hF : Irreducible F)
    (hf : ∀ i, eval (p i) F = 0) (hg : ∀ i, eval (p i) G = 0)
    (hM : F.totalDegree * G.totalDegree < Fintype.card ι) : F ∣ G := by
  by_contra hnd
  exact (card_le_degree_product hp hF hf hg hnd).not_gt hM

/-- §4.1 原多项式空间中，消失空间恰为乘法像。 -/
theorem ker_ev_eq_range [Fintype ι]
    (hp : Function.Injective (fun i => p i 0)) (hF : Irreducible F)
    (hf : ∀ i, eval (p i) F = 0)
    (hM : F.totalDegree * (F.totalDegree + d) < Fintype.card ι) :
    (ev p (F.totalDegree + d)).ker =
      (times F d (F.totalDegree + d) le_rfl).range := by
  apply le_antisymm
  · intro G hG
    have hg : ∀ i, eval (p i) G.val = 0 := fun i =>
      congrFun (LinearMap.mem_ker.mp hG) i
    have hdeg := (mem_restrictTotalDegree _ _ _).mp G.property
    obtain ⟨q, hq⟩ := dvd_of_many_zeros hp hF hf hg
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ hdeg) hM)
    rw [hq] at hdeg
    exact ⟨⟨q, (mem_restrictTotalDegree _ _ _).mpr (bound_quotient hF.ne_zero hdeg)⟩,
      Subtype.ext hq.symm⟩
  · rintro _ ⟨q, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    change eval (p i) (F * q.val) = 0
    rw [map_mul, hf, zero_mul]

/-- §4.1 的秩为 nⱼ − nⱼ₋ₑ，这里 j = deg F + d。 -/
theorem rank_ev [Fintype ι]
    (hp : Function.Injective (fun i => p i 0)) (hF : Irreducible F)
    (hf : ∀ i, eval (p i) F = 0)
    (hM : F.totalDegree * (F.totalDegree + d) < Fintype.card ι) :
    finrank ℚ (ev p (F.totalDegree + d)).range = dim (F.totalDegree + d) - dim d := by
  have h := (ev p (F.totalDegree + d)).finrank_range_add_finrank_ker
  rw [ker_ev_eq_range hp hF hf hM, LinearMap.finrank_range_of_inj
    (times_injective hF.ne_zero le_rfl), rank_P, rank_P] at h
  omega

end ConvexGraph.Bezout
