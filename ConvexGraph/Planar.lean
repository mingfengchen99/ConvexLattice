import ConvexGraph.Lemma41

/-!
# §5. A reduced planar basis

We minimize the sum of the two sup norms over integer bases. Rounding one
coordinate ratio then bounds the product of those norms by twice the
absolute determinant of the real change of coordinates.
-/

noncomputable section
namespace ConvexGraph.Packing.Tube

variable (T : Tube)

/-- Weighted size of an integer direction in the tube coordinates. -/
def size (r s : ℤ) : ℝ :=
  max |T.q * ((r : ℝ) + T.γ * ((s : ℝ) - (r : ℝ) * T.σ))|
      |T.P * ((s : ℝ) - (r : ℝ) * T.σ)|

theorem size_nonneg (r s : ℤ) : 0 ≤ T.size r s := (abs_nonneg _).trans (le_max_left _ _)

/-- Recover bounds in the physical coordinates by inverting the two shears. -/
theorem size_bounds {r s : ℤ} {B : ℝ} (hb : T.size r s ≤ B) :
    |(r : ℝ)| ≤ B / T.q + |T.γ| * (B / T.P) ∧ |(s : ℝ) - (r : ℝ) * T.σ| ≤ B / T.P := by
  obtain ⟨hx, hy⟩ := max_le_iff.mp hb
  rw [abs_mul, abs_of_pos T.q_pos, mul_comm] at hx
  rw [abs_mul, abs_of_pos T.P_pos, mul_comm] at hy
  have he := (le_div_iff₀ T.P_pos).mpr hy
  refine ⟨?_, he⟩
  let y := (s : ℝ) - (r : ℝ) * T.σ
  calc
    _ = |(r : ℝ) + T.γ * y - T.γ * y| := by rw [add_sub_cancel_right]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add ((le_div_iff₀ T.q_pos).mpr hx)
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left he (abs_nonneg _))))

private def sx (r s : ℤ) : ℝ := T.q * ((r : ℝ) + T.γ * ((s : ℝ) - (r : ℝ) * T.σ))
private def sy (r s : ℤ) : ℝ := T.P * ((s : ℝ) - (r : ℝ) * T.σ)

private theorem size_shear (u v r s n : ℤ) :
    T.size (u + n*r) (v + n*s) =
      max |T.sx u v + (n : ℝ) * T.sx r s| |T.sy u v + (n : ℝ) * T.sy r s| := by
  unfold size sx sy
  push_cast
  congr 2 <;> ring

/-- Adding an integer multiple of a second direction. -/
theorem size_add_mul (u v r s n : ℤ) :
    T.size (u + n*r) (v + n*s) ≤ T.size u v + |(n : ℝ)| * T.size r s := by
  rw [T.size_shear]
  have aux (a b : ℝ) (ha : |a| ≤ T.size u v) (hb : |b| ≤ T.size r s) :
      |a + (n : ℝ) * b| ≤ T.size u v + |(n : ℝ)| * T.size r s := by
    refine (abs_add_le _ _).trans (add_le_add ha ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  exact max_le (aux _ _ (le_max_left _ _) (le_max_left _ _))
    (aux _ _ (le_max_right _ _) (le_max_right _ _))

/-- The sublevel sets of the weighted size are finite on the integer lattice. -/
private theorem bounded_directions (B : ℝ) :
    ∃ F : Finset (ℤ × ℤ), ∀ r s : ℤ, T.size r s ≤ B → (r, s) ∈ F := by
  let R := B / T.q + |T.γ| * (B / T.P)
  let S := B / T.P + R * |T.σ|
  refine ⟨(Finset.Icc ⌈-R⌉ ⌊R⌋) ×ˢ (Finset.Icc ⌈-S⌉ ⌊S⌋), ?_⟩
  intro r s hs
  obtain ⟨h₁, h₂⟩ := T.size_bounds hs
  have h₃ : |(s : ℝ)| ≤ S := by
    calc
      _ = |(s : ℝ) - (r : ℝ) * T.σ + (r : ℝ) * T.σ| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₂
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))))
  have aux {a : ℤ} {b : ℝ} (h : |(a : ℝ)| ≤ b) : a ∈ Finset.Icc ⌈-b⌉ ⌊b⌋ :=
    Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (abs_le.mp h).1, Int.le_floor.mpr (abs_le.mp h).2⟩
  exact Finset.mem_product.mpr ⟨aux h₁, aux h₃⟩

/-- A minimizing integer basis exists because we can restrict to bases
with both sizes bounded by the cost of the standard basis. -/
private theorem minimal_basis :
    ∃ r s u v : ℤ, |r*v - s*u| = 1 ∧ T.size r s ≤ T.size u v ∧
      ∀ a b c d : ℤ, |a*d - b*c| = 1 →
        T.size r s + T.size u v ≤ T.size a b + T.size c d := by
  let B := T.size 1 0 + T.size 0 1
  obtain ⟨F, hF⟩ := T.bounded_directions B
  let C := (F ×ˢ F).filter fun z => |z.1.1 * z.2.2 - z.1.2 * z.2.1| = 1
  let cost := fun z : (ℤ × ℤ) × ℤ × ℤ => T.size z.1.1 z.1.2 + T.size z.2.1 z.2.2
  have hC {a b c d : ℤ} (h : |a*d - b*c| = 1) (hle : T.size a b + T.size c d ≤ B) :
      ((a,b),(c,d)) ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hF _ _ ?_, hF _ _ ?_⟩, h⟩
    · exact (le_add_of_nonneg_right (T.size_nonneg _ _)).trans hle
    · exact (le_add_of_nonneg_left (T.size_nonneg _ _)).trans hle
  have hstd : ((1,0),(0,1)) ∈ C := hC (by norm_num) le_rfl
  obtain ⟨⟨⟨r,s⟩,⟨u,v⟩⟩, hmem, hmin⟩ :=
    Finset.exists_min_image C cost ⟨_, hstd⟩
  have hdet : |r*v - s*u| = 1 := (Finset.mem_filter.mp hmem).2
  have hleast (a b c d : ℤ) (h : |a*d - b*c| = 1) :
      T.size r s + T.size u v ≤ T.size a b + T.size c d := by
    rcases le_total (T.size a b + T.size c d) B with hle | hle
    · exact hmin _ (hC h hle)
    · exact (hmin _ hstd).trans hle
  rcases le_total (T.size r s) (T.size u v) with hle | hle
  · exact ⟨r,s,u,v,hdet,hle,hleast⟩
  · refine ⟨u,v,r,s,?_,hle,?_⟩
    · rwa [mul_comm u s, mul_comm v r, abs_sub_comm]
    · rw [add_comm]
      exact hleast

/-- If the first coordinate of the shorter vector has maximal absolute value,
round along that coordinate. The determinant controls the residual error in
the other coordinate. No division by a potentially small determinant is needed. -/
private theorem reduced_estimate {a b c d : ℝ} (hba : |b| ≤ |a|)
    (hord : |a| ≤ max |c| |d|)
    (hmin : ∀ n : ℤ, max |c| |d| ≤ max |c + (n : ℝ)*a| |d + (n : ℝ)*b|) :
    |a| * max |c| |d| ≤ 2 * |a*d - b*c| := by
  by_cases ha : a = 0
  · rw [ha, abs_zero, zero_mul]
    positivity
  let n := - round (c / a)
  have hc : |c + (n : ℝ)*a| ≤ |a| / 2 := by
    have he : c + (n : ℝ)*a = (c / a - (round (c / a) : ℝ)) * a := by
      unfold n
      rw [Int.cast_neg, sub_mul, div_mul_cancel₀ _ ha]
      ring
    rw [he, abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_sub_round _) (abs_nonneg a)).trans_eq (by ring)
  have hle : |a| * max |c| |d| ≤ |a*d - b*c| + |a| * (|a| / 2) := by
    refine (mul_le_mul_of_nonneg_left (hmin n) (abs_nonneg a)).trans ?_
    rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
    refine max_le ?_ ?_
    · exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans
        (le_add_of_nonneg_left (abs_nonneg _))
    · rw [← abs_mul, show a * (d + (n : ℝ)*b) =
        a*d - b*c + b * (c + (n : ℝ)*a) by ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul hba hc (abs_nonneg _) (abs_nonneg _)
  linarith only [hle, mul_le_mul_of_nonneg_left hord (abs_nonneg a)]

/-- Product bound for a unimodular basis. In particular its first column
already has coprime integer coordinates. -/
theorem planar_basis_unit :
    ∃ r s u v : ℤ, |r*v - s*u| = 1 ∧ T.size r s ≤ T.size u v ∧
      T.size r s * T.size u v ≤ 2 * (T.q*T.P) := by
  obtain ⟨r,s,u,v,hdet,hord,hmin⟩ := T.minimal_basis
  refine ⟨r,s,u,v,hdet,hord,?_⟩
  have hd : |T.sx r s * T.sy u v - T.sy r s * T.sx u v| = T.q*T.P := by
    have hc : |(r : ℝ) * v - (s : ℝ) * u| = 1 := by exact_mod_cast hdet
    calc
      _ = |T.q*T.P * ((r : ℝ) * v - (s : ℝ) * u)| := by
        unfold sx sy
        congr 1
        ring
      _ = _ := by rw [abs_mul, abs_of_pos (mul_pos T.q_pos T.P_pos), hc, mul_one]
  have hred (n : ℤ) :
      max |T.sx u v| |T.sy u v| ≤
        max |T.sx u v + (n : ℝ) * T.sx r s| |T.sy u v + (n : ℝ) * T.sy r s| := by
    rw [← T.size_shear]
    have hn : |r * (v + n*s) - s * (u + n*r)| = 1 := by
      rwa [show r * (v + n*s) - s * (u + n*r) = r*v - s*u by ring]
    exact le_of_add_le_add_left (hmin _ _ _ _ hn)
  change max |T.sx r s| |T.sy r s| ≤ max |T.sx u v| |T.sy u v| at hord
  change max |T.sx r s| |T.sy r s| * max |T.sx u v| |T.sy u v| ≤ _
  rcases le_total |T.sy r s| |T.sx r s| with h | h
  · rw [max_eq_left h] at hord ⊢
    rw [← hd]
    exact reduced_estimate h hord hred
  · rw [max_eq_right h, max_comm |T.sx u v|] at hord ⊢
    rw [← hd, abs_sub_comm]
    apply reduced_estimate h hord
    intro n
    rw [max_comm, max_comm |T.sy u v + _|]
    exact hred n

/-- Two independent integer directions with ordered weighted sizes
and product at most twice the covolume. -/
theorem planar_basis :
    ∃ r s u v : ℤ, r*v - s*u ≠ 0 ∧ T.size r s ≤ T.size u v ∧
      T.size r s * T.size u v ≤ 2 * (T.q*T.P) := by
  obtain ⟨r,s,u,v,hdet,h⟩ := T.planar_basis_unit
  exact ⟨r,s,u,v,abs_pos.mp (hdet.symm ▸ zero_lt_one),h⟩

end ConvexGraph.Packing.Tube
