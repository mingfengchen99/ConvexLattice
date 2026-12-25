import ConvexGraph.Degrees
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# §4.3  Passage from the volume ratio to the exponent η

Use u = qP and v = h/P. The argument keeps integer powers until the
single comparison of the odd-column loss with N^(ηk).
-/
noncomputable section

namespace ConvexGraph.Packing

def volumeFactor (j : ℕ) (u v : ℝ) : ℝ := u ^ wt j * v ^ oddCount j

theorem volume_pos (j : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < volumeFactor j u v := by
  unfold volumeFactor
  positivity

theorem volume_comparison (e d : ℕ) {u v b N η : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 1 ≤ v) (hv' : v ≤ b * N)
    (hb : 1 ≤ b) (hN : 1 ≤ N)
    (hdeg : (↑(e * (e+d+1)) : ℝ) ≤ η * (dim d : ℝ)) :
    volumeFactor (e+d) u v ≤
      (b ^ (e * (e+d+1))) * (N ^ η * u ^ e) ^ dim d * volumeFactor d u v := by
  have hn := zero_lt_one.trans_le hN
  have hv0 := zero_lt_one.trans_le hv
  have hb0 := zero_lt_one.trans_le hb
  have he := Real.rpow_le_rpow_of_exponent_le hN hdeg
  rw [Real.rpow_natCast, Real.rpow_mul_natCast hn.le] at he
  have hp := pow_le_pow_of_le_one hu.le hu' (wt_gap e d)
  have ho := pow_le_pow_right₀ hv (odd_gap e d)
  rw [pow_add, pow_mul] at hp
  rw [pow_add] at ho
  have hl : v ^ (e * (e+d+1)) ≤ b ^ (e * (e+d+1)) * (N ^ η) ^ dim d := by
    refine (pow_le_pow_left₀ hv0.le hv' _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hc := ho.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  unfold volumeFactor
  rw [mul_pow]
  exact (mul_le_mul hp hc (by positivity) (by positivity)).trans_eq (by ring)

/-- Scalar conclusion of Lemma 4.1. K is the constant furnished by compactness. -/
theorem coefficient_of_volume (e d : ℕ) {W K u v b N η : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 1 ≤ v) (hv' : v ≤ b * N)
    (hb : 1 ≤ b) (hN : 1 ≤ N) (hK : 0 < K)
    (hdeg : (↑(e * (e+d+1)) : ℝ) ≤ η * (dim d : ℝ))
    (hpack : (volumeFactor (e+d) u v)⁻¹ * W ^ dim d ≤ K * (volumeFactor d u v)⁻¹) :
    W ≤ max 1 (K * b ^ (e * (e+d+1))) * (N ^ η * u ^ e) := by
  have hn := zero_lt_one.trans_le hN
  have h0 := zero_lt_one.trans_le hv
  have hj := volume_pos (e+d) hu h0
  have hd := volume_pos d hu h0
  have ht := volume_comparison e d hu hu' hv hv' hb hN hdeg
  rw [inv_mul_le_iff₀ hj, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hd] at hpack
  have hk := dim_pos d
  let C := max 1 (K * b ^ (e * (e+d+1)))
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hc : K * b ^ (e * (e+d+1)) ≤ C ^ dim d := by
    refine (le_max_right 1 _).trans ?_
    exact le_self_pow₀ hC hk.ne'
  change W ≤ C * _
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [mul_pow C]
  apply le_of_mul_le_mul_right _ hd
  calc
    _ ≤ volumeFactor (e+d) u v * K := hpack
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right ht hK.le).trans ?_
      calc
        _ = K * b ^ (e * (e+d+1)) * (N ^ η * u ^ e) ^ dim d * volumeFactor d u v := by
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (by positivity)) hd.le

end ConvexGraph.Packing
