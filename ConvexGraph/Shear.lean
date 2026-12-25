import ConvexGraph.Cubic

/-!
# §§3.1, 7 · 消去三次项的切变

取 t = x/(ρN)，D = H/(ρN)，w = dt/3，则 y = ax²(1+w)。
平移后的横坐标为 x(1+z)，其中 z = ct(1+w)/6。
差 w-2z 只含系数差 d-c 与二阶小量。
-/

namespace ConvexGraph

private theorem normalized_shear {c d t D : ℝ} (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (hdc : |d-c| ≤ D) (ht : 0 ≤ t) (htD : t ≤ D) (hD : D ≤ 1) :
    let w := d * t / 3
    let z := c * t * (1 + w) / 6
    |1 + z| ≤ 2 ∧ |1 + w - (1 + z) ^ 2| ≤ (4 * D) ^ 2 := by
  intro w z
  have hn := ht.trans htD
  have hc' : |c * t| ≤ D := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_left ht hc).trans htD
  have hw : |w| ≤ D := by
    unfold w
    rw [abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [hn, htD, mul_le_of_le_one_left ht hd]
  have hw' : |1 + w| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith only [hw, hD]
  have hz : |z| ≤ D := by
    unfold z
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith only [hn, mul_le_mul hc' hw' (abs_nonneg _) hn]
  have hr : |w - 2 * z| ≤ D ^ 2 := by
    have hr' : |d - c - c * w| ≤ D + D := by
      refine (abs_sub _ _).trans (add_le_add hdc ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hw
    rw [show w - 2 * z = (d - c - c * w) * t / 3 by unfold z w; ring,
      abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [sq_nonneg D, mul_le_mul hr' htD ht (add_nonneg hn hn)]
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith only [hz, hD]
  · rw [show 1 + w - (1 + z)^2 = w - 2*z - z^2 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_pow]
    linarith only [hr, sq_nonneg D, pow_le_pow_left₀ (abs_nonneg _) hz 2]

/-- 适用于 BV 与 Lipschitz 两种情况的物理坐标估计。
采用稍宽的 P = 4Hh/(ρN)，避免对余项再开平方。 -/
theorem shear_cubic {N ρ h H x y c d : ℝ} (hN : 0 < N) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hx : 0 ≤ x) (hxh : x ≤ h) (hhH : h ≤ H) (hH : 4 * H ≤ ρ * N)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) (hdc : |d-c| ≤ H/N)
    (hy : y = ρ / (2 * N) * x ^ 2 + d / (6 * N ^ 2) * x ^ 3) :
    |x + c / (3 * ρ ^ 2) * y| ≤ 2 * h ∧
    |y - ρ / (2 * N) * (x + c / (3 * ρ ^ 2) * y) ^ 2| ≤
      ρ / (2 * N) * (4 * H * h / (ρ * N)) ^ 2 := by
  let t := x / (ρ * N)
  let D := H / (ρ * N)
  let w := d * t / 3
  let z := c * t * (1 + w) / 6
  have hH₀ := (hx.trans hxh).trans hhH
  have hρN := mul_pos hρ hN
  have hde : |d-c| ≤ D := hdc.trans
    (div_le_div_of_nonneg_left hH₀ hρN (mul_le_of_le_one_left hN.le hρ'))
  have htD : t ≤ D := div_le_div_of_nonneg_right (hxh.trans hhH) hρN.le
  have hD : D ≤ 1 := (div_le_one hρN).mpr (by linarith only [hH, hH₀])
  obtain ⟨hz, he⟩ := normalized_shear hc hd hde (div_nonneg hx hρN.le) htD hD
  have hy' : y = ρ / (2 * N) * x ^ 2 * (1 + w) := by
    rw [hy]
    unfold w t
    field_simp
    ring
  have hu : x + c / (3 * ρ ^ 2) * y = x * (1 + z) := by
    rw [hy']
    unfold z t
    field_simp
    ring
  rw [hu]
  constructor
  · rw [abs_mul, abs_of_nonneg hx, mul_comm 2]
    exact mul_le_mul hxh hz (abs_nonneg _) (hx.trans hxh)
  · rw [hy', mul_pow x, ← mul_assoc, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ρ / (2 * N) * x ^ 2)]
    calc
      _ ≤ ρ / (2*N) * h ^ 2 * (4 * D) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxh 2) (by positivity))
          he (abs_nonneg _) (by positivity)
      _ = _ := by unfold D; field_simp

open Set

/-- 只需控制从左端点到每个点的三阶导数振幅。取 H = h 即适用于
三阶导数的 Lipschitz 常数为 1 的情形。 -/
theorem shear_physical {f : ℝ → ℝ} {N X₀ X h H : ℝ} (hf : Regular 3 1 f)
    (hN : 0 < N) (ha : X₀ / N ∈ unitSeg) (hb : X / N ∈ unitSeg)
    (hX : X₀ ≤ X) (hxh : X - X₀ ≤ h) (hhH : h ≤ H)
    (hρ : 0 < jet 2 f (X₀ / N)) (hH : 4 * H ≤ jet 2 f (X₀ / N) * N)
    (hω : ∀ t ∈ Icc (X₀ / N) (X / N), |jet 3 f t - jet 3 f (X₀ / N)| ≤ H / N) :
    let ρ := jet 2 f (X₀ / N)
    let y := N * f (X / N) - N * f (X₀ / N) - jet 1 f (X₀ / N) * (X - X₀)
    let u := X - X₀ + jet 3 f (X₀ / N) / (3 * ρ ^ 2) * y
    |u| ≤ 2 * h ∧ |y - ρ / (2 * N) * u ^ 2| ≤
      ρ / (2 * N) * (4 * H * h / (ρ * N)) ^ 2 := by
  obtain ⟨d,hd,hdc,hy⟩ := physical_cubic hf hN ha hb hX hω
  exact shear_cubic hN hρ ((le_abs_self _).trans (hf.2.2 2 (by decide) _ ha))
    (sub_nonneg.mpr hX) hxh hhH hH (hf.2.2 3 le_rfl _ ha) hd hdc hy

end ConvexGraph
