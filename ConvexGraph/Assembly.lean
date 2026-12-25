import ConvexGraph.PackedGroup
import ConvexGraph.Reduction
import ConvexGraph.Vertical

/-!
# Where §§2, 4 and 6 meet

BVTube.lean and Direction.lean prove the two inputs used here. Main.lean
combines them with the reduction below. This module selects all parameters, invokes the
packed-factor theorem, rules out vertical directions and applies the count.
-/

noncomputable section

namespace ConvexGraph

open Groups Packing

/-- The tube width is tied to the actual span in the error term, even for BV. -/
def LocalTube {f : ℝ → ℝ} {N : ℝ} {L : ℕ} (τ b : ℝ)
    (i : Index (hits f N) L) (T : Tube) : Prop :=
  let t := param (hits f N) L N i
  let ρ := jet 2 f t
  let H := N ^ (1 / 2 - τ)
  T.σ = jet 1 f t ∧ T.ContainsGroup b i ∧
  T.q * T.P ≤ b * N ^ (-(7 * τ / 2)) ∧ T.h / T.P ≤ b * N ∧
  T.q ≤ b * ρ * Groups.span (hits f N) L i ^ 2 / N ∧
  (T.P + |T.γ| * T.q) * ρ ≤ b * H ^ 2 / N

/-- Analytic input from §§3.1 and 7, stated on a single good group. -/
def BVTubeEstimate : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 / 20 →
  ∃ b N₀ : ℝ, 1 ≤ b ∧ ∀ N ≥ N₀, 2 ≤ N →
  ∀ f : ℝ → ℝ, BVSeparate 1 f → ∀ L ≥ 3, ∀ i : Index (hits f N) L,
    GoodShort (N ^ (1 / 2 - τ)) i → ∃ T : Tube, LocalTube τ b i T

/-- Lattice input from §5. A nonzero vector is sufficient. Positivity of its
first coordinate is handled below. -/
def PackedDirectionEstimate : Prop :=
  ∀ (D j : ℕ) (η K : ℝ), 2 ≤ D → D < j → 0 < η → 0 < K →
  ∃ C : ℝ, 0 < C ∧ ∀ N ≥ (1 : ℝ), ∀ (T : Tube) (L : ℕ) (X : Fin L → ℕ) (Y : Fin L → ℤ),
    T.HasPackedFactor D j η K N X Y →
    ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧
      |(r : ℝ)| ≤ C * N ^ η * (T.P + |T.γ| * T.q) ∧
      |(s : ℝ) - (r : ℝ) * T.σ| ≤ C * N ^ η * T.q

/-- Convert the two inequalities on a nonzero vector to the exact input of §6. -/
theorem direction_of_bounds {f : ℝ → ℝ} {N τ b M : ℝ} {L : ℕ}
    {i : Index (hits f N) L} {T : Tube} {r s : ℤ}
    (hN : 0 < N) (hf : Regular 3 1 f) (hL : 3 ≤ L) (hb : 1 ≤ b) (hM : 0 < M)
    (hi : GoodShort (N ^ (1 / 2 - τ)) i) (ht : LocalTube τ b i T)
    (hH : N ^ (1 / 2 - τ) ≤ Real.sqrt N / 2)
    (hsmall : 4 * (M * b * (N ^ (1 / 2 - τ)) ^ 2 / N) ≤ 1)
    (hne : r ≠ 0 ∨ s ≠ 0) (hr : |(r : ℝ)| ≤ M * (T.P + |T.γ| * T.q))
    (hs : |(s : ℝ) - (r : ℝ) * T.σ| ≤ M * T.q) :
    GroupDirection (N ^ (1 / 2 - τ)) (M * b) i := by
  let H := N ^ (1 / 2 - τ)
  let h := Groups.span (hits f N) L i
  let t := param (hits f N) L N i
  let ρ := jet 2 f t
  have hb' := zero_lt_one.trans_le hb
  have hρ : 0 < ρ := lt_trans (by positivity)
    (short_curvature hN hL (hH.trans (half_le_self (Real.sqrt_nonneg N))) hf hi.1)
  have hρ' : ρ ≤ 1 := (le_abs_self _).trans (hf.2.2 2 (by decide) t (param_mem hN i))
  have hh : 0 ≤ h := zero_le_one.trans (span_ge_one (by omega) i)
  have hh' : h ≤ H := (Finset.mem_filter.mp hi.1).2
  obtain ⟨hσ,_,_,_,hq,hp⟩ := ht
  have ha : M * T.q ≤ M * b * ρ * h ^ 2 / N := by
    refine (mul_le_mul_of_nonneg_left hq hM.le).trans_eq ?_
    change M * (b * ρ * h ^ 2 / N) = _
    ring
  have ha' : M * T.q < 1 := by
    refine ha.trans_lt (lt_of_le_of_lt ?_ (show M * b * H ^ 2 / N < 1 by
      unfold H; linarith only [hsmall]))
    exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_of_le_one_right (by positivity) hρ')
      (pow_le_pow_left₀ hh hh' 2) (sq_nonneg h) (by positivity)) hN.le
  obtain ⟨r',s',hr',hr'',hs'⟩ := positive_direction hne hr hs ha'
  rw [hσ] at hs'
  refine ⟨r',s',hr',?_,hs'.trans ha⟩
  calc
    (r' : ℝ) * ρ ≤ M * (T.P + |T.γ| * T.q) * ρ := mul_le_mul_of_nonneg_right hr'' hρ.le
    _ ≤ M * b * H ^ 2 / N := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hp hM.le).trans_eq (by unfold H; ring)

/-- The factor, group size, scale threshold and constants are chosen once.
Only the two local estimates remain as inputs. -/
theorem local_directions_of_estimates (htube : BVTubeEstimate) (hdir : PackedDirectionEstimate) :
    BVLocalDirections := by
  intro ε hε
  let τ : ℝ := min (ε / 20) (1 / 40)
  let η := τ / 20
  have hτ : 0 < τ := by unfold τ; positivity
  have hτε : τ ≤ ε := (min_le_left _ _).trans (by linarith)
  have hτ' : τ < 1 / 20 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη : 0 < η := by unfold η; positivity
  have hτη : η < τ := by unfold η; linarith
  obtain ⟨b,N₁,hb,ht⟩ := htube τ hτ hτ'
  obtain ⟨D,j,K,N₂,hD,hj,hK,_,hp⟩ :=
    packed_full_group (show 0 < 7 * τ / 2 by positivity) hη hb
  obtain ⟨C,hC,hd⟩ := hdir D j η K hD hj hη hK
  let L := D*j+1
  have hL : 3 ≤ L := by
    have := Nat.mul_le_mul hD (show 1 ≤ j by omega)
    unfold L
    omega
  have hb' := zero_lt_one.trans_le hb
  refine ⟨L,τ,η,C*b,max (max N₁ N₂) (Counting.scaleThreshold (C*b) τ),
    hL,hτε,hη,hτη,mul_pos hC hb',?_⟩
  intro f hf N hbig hN i hi
  obtain ⟨h₁₂,h₃⟩ := max_le_iff.mp hbig
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h₁₂
  have hn : 1 ≤ N := by linarith
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨hH,hsmall⟩ := Counting.scale_conditions hn hη.le hτη h₃
  obtain ⟨T,ht'⟩ := ht N h₁ hN f hf L hL i hi
  obtain ⟨Y,_,hpacked⟩ := hp L (Nat.lt_succ_self _) N h₂ f hf.1.1 i T
    ht'.2.2.1 ht'.2.2.2.1 ht'.2.1
  obtain ⟨r,s,hne,hr,hs⟩ := hd N hn T L _ Y hpacked
  rw [mul_right_comm C b (N ^ η)] at hsmall ⊢
  exact direction_of_bounds hn' hf.1 hL hb (mul_pos hC (Real.rpow_pos_of_pos hn' η))
    hi ht' hH hsmall hne hr hs

/-- Conditional assembly of Theorems 1.2 and 1.1. -/
theorem main_of_estimates (htube : BVTubeEstimate) (hdir : PackedDirectionEstimate) :
    MainBV ∧ MainLip ∧ MainC4 :=
  main_of_local_directions (local_directions_of_estimates htube hdir)

end ConvexGraph
