import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Defs

/-!
# Lattice points on strictly convex C⁴ graphs · 形式化起点

`MainC4`、`MainLip`、`MainBV`、`MainC3` 是目标命题的定义。
`main_of_core` 证明前三个目标可归约到同一个 `BVCore`。
`Main.lean` 证明了 `BVCore` 及前三个目标。`C3Main.lean` 证明了第 9 节的 `MainC3`。
-/

noncomputable section

open Set
open scoped ENNReal NNReal

namespace ConvexGraph

abbrev unitSeg : Set ℝ := Icc 0 1

/-- 只枚举非负整数横坐标。纵坐标的整数见证可以是负数。 -/
def hits (f : ℝ → ℝ) (N : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊N⌋₊ + 1)).filter fun x =>
    ∃ y : ℤ, N * f ((x : ℝ) / N) = (y : ℝ)

def count (f : ℝ → ℝ) (N : ℝ) : ℕ := (hits f N).card

theorem mem_hits {f : ℝ → ℝ} {N : ℝ} (hN : 0 ≤ N) {x : ℕ} :
    x ∈ hits f N ↔ (x : ℝ) ≤ N ∧ ∃ y : ℤ, N * f ((x : ℝ) / N) = (y : ℝ) := by
  classical
  simp only [hits, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hN]

theorem count_le (f : ℝ → ℝ) (N : ℝ) : count f N ≤ ⌊N⌋₊ + 1 := by
  classical
  unfold count hits
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- §1.1 中的单射 x ↦ b*x。只要求 b 为正整数，N 仍为实数。 -/
theorem count_rescale (f : ℝ → ℝ) {N : ℝ} (hN : 0 < N) (b : ℕ) (hb : 0 < b) :
    count f N ≤ count (fun t => f t / b) (b * N) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply Finset.card_le_card_of_injOn (fun x : ℕ => b * x)
  · intro x hx
    obtain ⟨hxN, y, hy⟩ := (mem_hits hN.le).mp hx
    apply (mem_hits (mul_pos hb' hN).le).mpr
    rw [Nat.cast_mul]
    refine ⟨mul_le_mul_of_nonneg_left hxN hb'.le, y, ?_⟩
    rw [mul_div_mul_left _ _ hb'.ne', ← hy]
    field_simp
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hb h

/-- 端点采用区间内导数，对区间外的函数值不作任何假设。 -/
abbrev jet (r : ℕ) (f : ℝ → ℝ) := iteratedDerivWithin r f unitSeg

def Regular (k : ℕ) (B : ℝ) (f : ℝ → ℝ) : Prop :=
  StrictConvexOn ℝ unitSeg f ∧ ContDiffOn ℝ k f unitSeg ∧
  ∀ r : ℕ, r ≤ k → ∀ t ∈ unitSeg, |jet r f t| ≤ B

def LipHyp (B : ℝ) (f : ℝ → ℝ) : Prop :=
  Regular 3 B f ∧ ∀ x ∈ unitSeg, ∀ y ∈ unitSeg,
    |jet 3 f x - jet 3 f y| ≤ B * |x - y|

/-- 定理 1.2 中的和式界。M 是 0 到 3 阶导数的共同上界。 -/
def BVHyp (B : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ M ≤ B ∧ Regular 3 M f ∧
    eVariationOn (jet 3 f) unitSeg ≤ ENNReal.ofReal (B - M)

/-- 内部统一目标允许两项分别不超过 B。 -/
def BVSeparate (B : ℝ) (f : ℝ → ℝ) : Prop :=
  Regular 3 B f ∧ eVariationOn (jet 3 f) unitSeg ≤ ENNReal.ofReal B

/-- C 仅依赖 B、ε 以及固定的假设类型和指数。 -/
def UniformBound (H : ℝ → (ℝ → ℝ) → Prop) (α : ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ f : ℝ → ℝ, H B f → ∀ N : ℝ, 2 ≤ N →
      (count f N : ℝ) ≤ C * N ^ (α + ε)

def MainC4 : Prop := UniformBound (Regular 4) (1 / 2)
def MainLip : Prop := UniformBound LipHyp (1 / 2)
def MainBV : Prop := UniformBound BVHyp (1 / 2)
def MainC3 : Prop := UniformBound (Regular 3) (4 / 7)
def BVCore : Prop := UniformBound BVSeparate (1 / 2)

theorem c4_to_lip {B : ℝ} {f : ℝ → ℝ} (h : Regular 4 B f) : LipHyp B f := by
  obtain ⟨hconv, hdiff, hbound⟩ := h
  refine ⟨⟨hconv, hdiff.of_le (by norm_num), fun r hr => hbound r (by omega)⟩, ?_⟩
  have hd : DifferentiableOn ℝ (jet 3 f) unitSeg :=
    hdiff.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  have hd4 : ∀ t ∈ unitSeg, ‖derivWithin (jet 3 f) unitSeg t‖ ≤ B := by
    intro t ht
    rw [Real.norm_eq_abs, jet, ← iteratedDerivWithin_succ]
    exact hbound 4 le_rfl t ht
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le hd hd4 hy hx

theorem lip_to_bvSeparate {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ} (h : LipHyp B f) :
    BVSeparate B f := by
  refine ⟨h.1, ?_⟩
  let L : ℝ≥0 := ⟨B, hB⟩
  have hL : LipschitzOnWith L (jet 3 f) unitSeg := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    exact h.2 x hx y hy
  have hi : eVariationOn (id : ℝ → ℝ) unitSeg ≤ 1 := by
    have hm : MonotoneOn (id : ℝ → ℝ) unitSeg := monotone_id.monotoneOn unitSeg
    simpa [unitSeg] using hm.eVariationOn_le (a := 0) (b := 1)
      (by simp [unitSeg]) (by simp [unitSeg])
  calc
    _ ≤ (L : ℝ≥0∞) * eVariationOn (id : ℝ → ℝ) unitSeg :=
      hL.comp_eVariationOn_le (g := id) (s := unitSeg) (fun _ hx => hx)
    _ ≤ (L : ℝ≥0∞) * 1 := mul_le_mul_right hi _
    _ = _ := by
      rw [mul_one, ENNReal.coe_nnreal_eq]
      rfl

theorem sum_to_bvSeparate {B : ℝ} {f : ℝ → ℝ} (h : BVHyp B f) : BVSeparate B f := by
  obtain ⟨M, hM, hMB, ⟨hc, hd, hm⟩, hv⟩ := h
  exact ⟨⟨hc, hd, fun r hr t ht => (hm r hr t ht).trans hMB⟩,
    hv.trans (ENNReal.ofReal_le_ofReal (sub_le_self B hM))⟩

/-- 条件归约。BVCore 在 Main.lean 中证明。 -/
theorem main_of_core (core : BVCore) : MainBV ∧ MainLip ∧ MainC4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB ε hε
    obtain ⟨C, hC, h⟩ := core B hB ε hε
    exact ⟨C, hC, fun f hf => h f (sum_to_bvSeparate hf)⟩
  · intro B hB ε hε
    obtain ⟨C, hC, h⟩ := core B hB ε hε
    exact ⟨C, hC, fun f hf => h f (lip_to_bvSeparate (zero_le_one.trans hB) hf)⟩
  · intro B hB ε hε
    obtain ⟨C, hC, h⟩ := core B hB ε hε
    exact ⟨C, hC, fun f hf => h f (lip_to_bvSeparate (zero_le_one.trans hB) (c4_to_lip hf))⟩

section Packing
open Matrix
variable {R m k : Type*} [CommRing R] [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- §4.2 的补列恒等式。中间空间的指标已重标为 m ⊕ k。 -/
theorem det_completion (A : Matrix m (m ⊕ k) R) (D : Matrix k (m ⊕ k) R)
    (T : Matrix (m ⊕ k) m R) (B : Matrix (m ⊕ k) k R) (hAB : A * B = 0) :
    (fromRows A D).det * (fromCols T B).det = (A * T).det * (D * B).det := by
  rw [← det_mul, fromRows_mul_fromCols, hAB, det_fromBlocks_zero₁₂]

theorem det_completion_unit (A : Matrix m (m ⊕ k) R) (D : Matrix k (m ⊕ k) R)
    (T : Matrix (m ⊕ k) m R) (B : Matrix (m ⊕ k) k R)
    (hAB : A * B = 0) (hDB : D * B = 1) (hAT : A * T = 1) :
    (fromRows A D).det * (fromCols T B).det = 1 := by
  rw [det_completion A D T B hAB, hDB, hAT, det_one, det_one, one_mul]

/-- 在适配基中直接比较两个方阵的行列式。只需换基相容 G*C = B*E。 -/
theorem det_adapted (A : Matrix m (m ⊕ k) R) (D : Matrix k (m ⊕ k) R)
    (T : Matrix (m ⊕ k) m R) (B C : Matrix (m ⊕ k) k R)
    (G : Matrix (m ⊕ k) (m ⊕ k) R) (E : Matrix k k R)
    (hAB : A * B = 0) (hDB : D * B = 1) (hGC : G * C = B * E) :
    (fromRows A D).det * G.det * (fromCols T C).det =
      (A * G * T).det * E.det := by
  have h₁ : A * G * C = 0 := by
    rw [Matrix.mul_assoc, hGC, ← Matrix.mul_assoc, hAB, Matrix.zero_mul]
  have h₂ : D * G * C = E := by
    rw [Matrix.mul_assoc, hGC, ← Matrix.mul_assoc, hDB, Matrix.one_mul]
  rw [← det_mul, fromRows_mul, det_completion (A * G) (D * G) T C h₁, h₂]

end Packing

/-- §4.2 的分母论证。应用时 a、b 分别取 det(A*T)、det[T B]。 -/
theorem integral_of_prime_tests (q : ℚ)
    (test : ∀ p : ℕ, p.Prime → ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q * b = a) :
    ∃ z : ℤ, (z : ℚ) = q := by
  refine ⟨q.num, Rat.coe_int_num_of_den_eq_one ?_⟩
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨a, b, hb, h⟩ := test p hp
  have hb0 : b ≠ 0 := by
    intro hz
    exact hb (hz ▸ dvd_zero _)
  have heq : q = Rat.divInt a b := by
    rw [Rat.divInt_eq_div]
    exact (eq_div_iff (Int.cast_ne_zero.mpr hb0)).mpr h
  have hd' : (p : ℤ) ∣ (q.den : ℤ) := Int.natCast_dvd_natCast.mpr hd
  apply hb
  apply dvd_trans hd'
  rw [heq]
  exact Rat.den_dvd a b

/-- §4.3 的紧性步骤。令 F x T = det[T C(x)]，T 可取任意补列。
一次选出有限多个 T，使后续上界的常数与 x 无关。 -/
theorem uniform_completion {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) (F : X → ι → ℝ)
    (hc : ∀ i, ContinuousOn (fun x => F x i) s)
    (hn : ∀ x ∈ s, ∃ i, F x i ≠ 0) :
    ∃ (μ : ℝ) (I : Finset ι), 0 < μ ∧ ∀ x ∈ s, ∃ i ∈ I, μ ≤ |F x i| := by
  classical
  refine hs.induction_on (p := fun t => ∃ (μ : ℝ) (I : Finset ι), 0 < μ ∧
    ∀ x ∈ t, ∃ i ∈ I, μ ≤ |F x i|) ?_ ?_ ?_ ?_
  · exact ⟨1, ∅, zero_lt_one, by simp⟩
  · rintro a b hab ⟨μ, I, hμ, hi⟩
    exact ⟨μ, I, hμ, fun x hx => hi x (hab hx)⟩
  · rintro a b ⟨μ, I, hμ, hi⟩ ⟨β, J, hβ, hj⟩
    refine ⟨min μ β, I ∪ J, lt_min hμ hβ, ?_⟩
    rintro x (hx | hx)
    · obtain ⟨i, h, h'⟩ := hi x hx
      exact ⟨i, Finset.mem_union.mpr (.inl h), (min_le_left _ _).trans h'⟩
    · obtain ⟨i, h, h'⟩ := hj x hx
      exact ⟨i, Finset.mem_union.mpr (.inr h), (min_le_right _ _).trans h'⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hn x hx
    have hpos := abs_pos.mpr hi
    refine ⟨{y | |F x i| / 2 < |F y i|}, ?_, |F x i| / 2, {i}, half_pos hpos, ?_⟩
    · exact ((hc i).abs x hx).eventually (lt_mem_nhds (half_lt_self hpos))
    · exact fun y hy => ⟨i, Finset.mem_singleton_self _, le_of_lt hy⟩

end ConvexGraph
