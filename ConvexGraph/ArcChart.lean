import ConvexGraph.ArcDomain
import ConvexGraph.JoinTemplate
import ConvexGraph.ArcDecay

/-! # §8.2. The three scaled smooth joins -/

noncomputable section
namespace ConvexGraph.Endpoint

open Set Filter Topology
open scoped ContDiff

def model (θ : ℝ) : ℝ → ℝ :=
  if h : 1/4 ≤ θ ∧ θ ≤ 1 then (exists_template h.1 h.2).choose else 0

theorem model_spec (i : ℕ) :
    ContDiffOn ℝ ∞ (model (ratio i)) (Ioi (-7/2)) ∧
    (∀ x > (-7/2 : ℝ), 0 < deriv (deriv (model (ratio i))) x) ∧
    (∀ x > (-7/2 : ℝ), x ≤ -(1/64 : ℝ) → model (ratio i) x = 2 - Real.sqrt (4+x)) ∧
    (∀ x ≥ (1/64 : ℝ), model (ratio i) x = (ratio i-Real.sqrt (ratio i^2+x))/16) := by
  have h : 1/4 ≤ ratio i ∧ ratio i ≤ 1 := by
    rcases ratio_cases i with h|h|h <;> rw [h] <;> norm_num
  rw [model, dif_pos h]
  exact (exists_template h.1 h.2).choose_spec

def chart (i : ℕ) (t : ℝ) : ℝ :=
  Y (i+1) + a i * width i * model (ratio i) (coord i t)

theorem coord_mem {i : ℕ} {t : ℝ} (ht : t ∈ cell i) :
    coord i t ∈ Icc (-13/4 : ℝ) 1 := by
  have hw := width_pos i
  have hw' := width_pos (i+1)
  have hlo : X i - width i ^ 2 / 4 ≤ lower i := by
    cases i with
    | zero => rw [X_zero, lower, margin, zero_sub]
    | succ i => rw [lower]; linarith [sq_nonneg (width (i+1))]
  have hh := pow_le_pow_left₀ hw'.le (width_antitone (Nat.le_succ i)) 2
  obtain ⟨hl,hu⟩ := ht
  unfold upper at hu
  rw [coord, mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [X_step i, sq_nonneg (width i)]

theorem coord_gt {i : ℕ} {t : ℝ} (ht : t ∈ cell i) : -7/2 < coord i t :=
  lt_of_lt_of_le (by norm_num) (coord_mem ht).1

end ConvexGraph.Endpoint
