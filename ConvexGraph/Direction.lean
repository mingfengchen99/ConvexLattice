import ConvexGraph.ShortVector
import ConvexGraph.Leading
import ConvexGraph.Assembly

/-!
# §5. Rational direction from the packed coefficients

The choice of the constant precedes the curve, points, scales and factor.
The primitive-vector statement keeps track of the determinant for Lemma 5.1.
-/

namespace ConvexGraph

open Packing Adapted

theorem primitive_of_packed {D j : ℕ} {η K N : ℝ} {ι : Type*} [Fintype ι]
    {T : Tube} {X : ι → ℕ} {Y : ι → ℤ}
    (hη : 0 < η) (hK : 0 < K) (hN : 1 ≤ N) (hp : T.HasPackedFactor D j η K N X Y) :
    ∃ r s : ℤ, (∃ u v : ℤ, |r*v-s*u| = 1) ∧
      |(r : ℝ)| ≤ 2 * Tube.loss D K * N ^ η * (T.P + |T.γ| * T.q) ∧
      |(s : ℝ) - (r : ℝ) * T.σ| ≤ 2 * Tube.loss D K * N ^ η * T.q := by
  obtain ⟨e,he,heD,φ,c,_,_,hdeg,_,hc,hbound⟩ := hp
  refine T.short_vector hK (Real.one_le_rpow hN hη.le) (by omega : 0 < e) heD hdeg ?_
  intro r s
  have hv := mul_pos T.q_pos T.P_pos
  have hl := div_nonneg (T.size_nonneg r s) hv.le
  refine (leading_bound T hc r s).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (dim e))) (pow_nonneg hl e)).trans_eq ?_
  rw [div_pow]
  generalize T.q * T.P = z at hv ⊢
  field_simp

/-- §5 in the form needed by the BV summation. -/
theorem packedDirectionEstimate : PackedDirectionEstimate := by
  intro D j η K hD _ hη hK
  refine ⟨2 * Tube.loss D K, mul_pos (by norm_num) (Tube.loss_pos (by omega) hK), ?_⟩
  intro N hN T L X Y hp
  obtain ⟨r,s,⟨u,v,hu⟩,hr,hs⟩ := primitive_of_packed hη hK hN hp
  refine ⟨r,s,?_,hr,hs⟩
  by_contra! h
  simp [h.1,h.2] at hu

end ConvexGraph
