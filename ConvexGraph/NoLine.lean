import ConvexGraph.Triangle
import ConvexGraph.Monomial

/-!
# §3.4. Excluding a factor of degree one

Apply the oriented area estimate from §2 to three points, sorted by their
abscissae. Vanishing of an affine form on these points forces all its
coefficients to be zero, contradicting primitivity.
-/

namespace ConvexGraph.Packing

open ConvexGraph.Adapted

private def lineX : Idx 1 := ⟨(1, 0), by decide⟩
private def lineY : Idx 1 := ⟨(0, 1), by decide⟩
private def lineC : Idx 1 := ⟨(0, 0), by decide⟩

private theorem line_cases (r : Idx 1) : r = lineX ∨ r = lineY ∨ r = lineC := by
  have h : r.val = (1, 0) ∨ r.val = (0, 1) ∨ r.val = (0, 0) := by
    have := r.property
    simp only [Prod.ext_iff]
    omega
  exact h.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)

private theorem eval_line (x y : ℤ) (φ : Idx 1 → ℤ) :
    mon 1 x y ⬝ᵥ φ = x * φ lineX + (y * φ lineY + φ lineC) := by
  have hu : (Finset.univ : Finset (Idx 1)) = {lineX, lineY, lineC} := by
    ext r
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact line_cases r
  rw [dotProduct, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [mon, lineX, lineY, lineC]

private theorem affine_zero_of_area {a b c x y z u v w : ℝ} (hxy : x < y)
    (harea : 1 ≤ (y - x) * (w - v) - (z - y) * (v - u))
    (h₁ : x * a + (u * b + c) = 0) (h₂ : y * a + (v * b + c) = 0)
    (h₃ : z * a + (w * b + c) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hb : ((y - x) * (w - v) - (z - y) * (v - u)) * b = 0 := by
    linear_combination (y - x) * (h₃ - h₂) - (z - y) * (h₂ - h₁)
  have hb' := (mul_eq_zero.mp hb).resolve_left (zero_lt_one.trans_le harea).ne'
  rw [hb', mul_zero, zero_add] at h₁ h₂
  have ha : (y - x) * a = 0 := by linear_combination h₂ - h₁
  have ha' := (mul_eq_zero.mp ha).resolve_left (sub_pos.mpr hxy).ne'
  rw [ha', mul_zero, zero_add] at h₁
  exact ⟨ha', hb', h₁⟩

/-- At most two distinct hits of a strictly convex graph can lie on one
primitive affine equation. -/
theorem no_line_on_hits {f : ℝ → ℝ} {N : ℝ} {ι : Type*} [Fintype ι]
    (hN : 0 < N) (hf : StrictConvexOn ℝ unitSeg f) (X : ι → ℕ) (Y : ι → ℤ)
    (hx : Function.Injective X) (hh : ∀ i, X i ∈ hits f N)
    (hy : ∀ i, N * f ((X i : ℝ) / N) = (Y i : ℝ))
    (φ : Idx 1 → ℤ) (hp : Primitive φ) (hv : ∀ i, mon 1 (X i : ℤ) (Y i) ⬝ᵥ φ = 0) :
    Fintype.card ι ≤ 2 := by
  by_contra! hcard
  letI := LinearOrder.lift' X hx
  let p : Fin (Fintype.card ι) ↪o ι := Finset.univ.orderEmbOfFin Finset.card_univ
  let i := p ⟨0, by omega⟩
  let j := p ⟨1, by omega⟩
  let k := p ⟨2, hcard⟩
  have hij : X i < X j := show i < j from p.strictMono (Fin.mk_lt_mk.mpr (by decide))
  have hjk : X j < X k := show j < k from p.strictMono (Fin.mk_lt_mk.mpr (by decide))
  have harea := one_le_twiceArea hN hf (hh i) (hh j) (hh k) hij hjk
  rw [twiceArea, hy, hy, hy] at harea
  have hlin (l : ι) : (X l : ℝ) * φ lineX + ((Y l : ℝ) * φ lineY + φ lineC) = 0 := by
    have hl := hv l
    rw [eval_line] at hl
    exact_mod_cast hl
  obtain ⟨ha, hb, hc⟩ := affine_zero_of_area (by exact_mod_cast hij) harea
    (hlin i) (hlin j) (hlin k)
  obtain ⟨r, hr⟩ := hp 2 Nat.prime_two
  apply hr
  have hz : φ r = 0 := by
    rcases line_cases r with rfl | rfl | rfl
    · exact Int.cast_eq_zero.mp ha
    · exact Int.cast_eq_zero.mp hb
    · exact Int.cast_eq_zero.mp hc
  rw [hz]
  exact dvd_zero _

end ConvexGraph.Packing
