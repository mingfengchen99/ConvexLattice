import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# §8.1. A dyadic sequence of arc widths

The index starts at zero. Each block at level k begins when i + 4 reaches
4^k. A second dyadic subdivision, on k + 1, makes the total length one.
-/

noncomputable section
namespace ConvexGraph.Endpoint

def level (i : ℕ) : ℕ := Nat.log 4 (i + 4)
def depth (i : ℕ) : ℕ := level i + Nat.log 2 (level i + 1)
def width (i : ℕ) : ℝ := 1 / (3 * (2 : ℝ) ^ depth i)

theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

theorem level_pos (i : ℕ) : 0 < level i := Nat.log_pos (by decide) (by omega)

theorem level_mono : Monotone level :=
  fun _ _ h => Nat.log_mono_right (Nat.add_le_add_right h _)

theorem depth_mono : Monotone depth :=
  fun _ _ h => Nat.add_le_add (level_mono h)
    (Nat.log_mono_right (Nat.add_le_add_right (level_mono h) _))

theorem width_antitone : Antitone width := by
  intro i j h
  unfold width
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (depth_mono h)) (by norm_num))

private theorem log_step {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    Nat.log b (n + 1) ≤ Nat.log b n + 1 := by
  rw [← Nat.log_mul_base hb hn.ne']
  exact Nat.log_mono_right ((show n + 1 ≤ n * 2 by omega).trans (Nat.mul_le_mul_left n hb))

theorem depth_step (i : ℕ) : depth (i + 1) ≤ depth i + 2 := by
  have h₁ : level (i + 1) ≤ level i + 1 := by
    unfold level
    rw [show i + 1 + 4 = i + 4 + 1 by omega]
    exact log_step (by decide) (by omega)
  have h₂ : Nat.log 2 (level (i + 1) + 1) ≤ Nat.log 2 (level i + 1) + 1 :=
    (Nat.log_mono_right (Nat.add_le_add_right h₁ 1)).trans (log_step (by decide) (by omega))
  unfold depth
  omega

theorem depth_le (i : ℕ) : depth i + 2 ≤ 4 * (i + 1) := by
  induction i with
  | zero => decide
  | succ i ih => have := depth_step i; omega

theorem width_step (i : ℕ) :
    width (i + 1) = width i ∨ width (i + 1) = width i / 2 ∨ width (i + 1) = width i / 4 := by
  have h₁ : depth i ≤ depth (i + 1) := depth_mono (Nat.le_succ i)
  have h₂ := depth_step i
  have h : depth (i + 1) = depth i ∨ depth (i + 1) = depth i + 1 ∨
      depth (i + 1) = depth i + 2 := by omega
  unfold width
  rcases h with he | he | he
  · left; rw [he]
  · right; left; rw [he, pow_succ, ← mul_assoc, ← div_div]
  · right; right; rw [he, pow_add, ← mul_assoc, ← div_div]; norm_num

theorem width_inv_le (i : ℕ) :
    (width i)⁻¹ ≤ 3 * Real.sqrt ((i : ℝ) + 4) * ((level i : ℝ) + 1) := by
  have h₁ : (2 : ℝ) ^ level i ≤ Real.sqrt ((i : ℝ) + 4) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact_mod_cast Nat.pow_log_le_self 4 (by omega : i + 4 ≠ 0)
  have h₂ : (2 : ℝ) ^ Nat.log 2 (level i + 1) ≤ (level i : ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : level i + 1 ≠ 0)
  rw [width, one_div, inv_inv, depth, pow_add, ← mul_assoc]
  gcongr

open Finset

/-- Regroup a nonnegative series by the value of the integer logarithm.
The complete blocks have lengths (b−1)b^(k+1). -/
private theorem hasSum_log_blocks (b : ℕ) (hb : 1 < b) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a)
    (he : ∀ k : ℕ, ((b : ℝ) - 1) * b ^ (k + 1) * g (k + 1) = f k) :
    HasSum (fun i : ℕ => g (Nat.log b (i + b))) a := by
  let p := fun k : ℕ => b ^ (k + 1) - b
  let w := fun i : ℕ => g (Nat.log b (i + b))
  have hl (k : ℕ) : b ≤ b ^ (k + 1) := by
    simpa using Nat.pow_le_pow_right (Nat.zero_lt_of_lt hb) (Nat.le_add_left 1 k)
  have hp : StrictMono p := by
    intro i j h
    exact Nat.sub_lt_sub_right (hl i) (pow_lt_pow_right₀ hb (Nat.add_lt_add_right h 1))
  have hblock (k : ℕ) : ∑ i ∈ Ico (p k) (p (k+1)), w i = f k := by
    have hc : ((Ico (p k) (p (k+1))).card : ℝ) = ((b : ℝ) - 1) * b ^ (k + 1) := by
      rw [Nat.card_Ico, Nat.cast_sub (hp.monotone (Nat.le_succ k))]
      unfold p
      rw [Nat.cast_sub (hl (k+1)), Nat.cast_sub (hl k), Nat.cast_pow, Nat.cast_pow,
        pow_succ _ (k+1)]
      ring
    calc
      _ = ∑ _i ∈ Ico (p k) (p (k+1)), g (k+1) := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨hl,hu⟩ := mem_Ico.mp hi
        unfold p at hl hu
        unfold w
        rw [Nat.log_eq_of_pow_le_of_lt_pow (m := k+1) (by omega) (by omega)]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc, he]
  have hsum (k : ℕ) : ∑ i ∈ range (p k), w i = ∑ i ∈ range k, f i := by
    induction k with
    | zero => simp [p]
    | succ k ih =>
      rw [← sum_range_add_sum_Ico w (hp.monotone (Nat.le_succ k)), ih, hblock, sum_range_succ]
  have hm : Monotone (fun k : ℕ => ∑ i ∈ range k, w i) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (hg _)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => hg _) a).mpr
  apply (tendsto_iff_tendsto_subseq_of_monotone hm hp.tendsto_atTop).mpr
  exact hf.tendsto_sum_nat.congr fun k => (hsum k).symm

/-- The horizontal lengths of the parabolic arcs sum to one.
First sum over the base-four blocks, then over the base-two blocks. -/
theorem length_sum : HasSum (fun i : ℕ => 3 * (width i)^2) 1 := by
  have hpow (k : ℕ) : (4 : ℝ)^k = ((2 : ℝ)^k)^2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h₂ : HasSum (fun k : ℕ => 1 / (4 : ℝ) ^ Nat.log 2 (k+2)) 1 := by
    have h := hasSum_geometric_two.mul_left ((1 : ℝ) / 2)
    rw [show (1 : ℝ) / 2 * 2 = 1 by norm_num] at h
    refine hasSum_log_blocks 2 (by decide) (fun k => 1 / 4 ^ k) (fun _ => by positivity) h ?_
    intro k
    rw [hpow, pow_succ, div_pow]
    norm_num
    field_simp
    rw [pow_succ (2 : ℝ) k, mul_pow]
  refine hasSum_log_blocks 4 (by decide)
    (fun k => 3 * (1 / (3 * (2 : ℝ) ^ (k + Nat.log 2 (k + 1)))) ^ 2)
    (fun _ => by positivity) h₂ ?_
  intro k
  norm_num
  rw [hpow, hpow, pow_add _ (k+1)]
  field_simp

end ConvexGraph.Endpoint
