import ConvexGraph.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# §2.1 · 整数三角形与低曲率点

在原坐标区间上使用中值定理。整数条件只出现在二倍面积的下界中。
对任何满足三点跨度下界的有序点集，隔一个点求和给出基数估计。
-/

noncomputable section

open Set
namespace ConvexGraph

/-- 在原区间的任意子段上取中值，导数始终相对于 [0,1] 定义。 -/
theorem jet_mean_value {f : ℝ → ℝ} {a b : ℝ} {n k : ℕ}
    (hf : ContDiffOn ℝ k f unitSeg) (hn : n < k)
    (ha : a ∈ unitSeg) (hb : b ∈ unitSeg) (hab : a < b) :
    ∃ c ∈ Ioo a b, jet (n + 1) f c = (jet n f b - jet n f a) / (b - a) := by
  have hd : DifferentiableOn ℝ (jet n f) unitSeg :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hn)
      (uniqueDiffOn_Icc zero_lt_one)
  have hsub : Icc a b ⊆ unitSeg := Icc_subset_Icc ha.1 hb.2
  apply exists_hasDerivAt_eq_slope (jet n f) (jet (n + 1) f) hab
    (hd.continuousOn.mono hsub)
  intro x hx
  unfold jet; rw [iteratedDerivWithin_succ]
  exact (hd x (hsub (Ioo_subset_Icc_self hx))).hasDerivWithinAt.hasDerivAt
    (Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2) hsub)

/-- 整数格点的横坐标除以 N 后落在原区间。 -/
theorem hit_mem_unitSeg {f : ℝ → ℝ} {N : ℝ} (hN : 0 < N) {x : ℕ}
    (hx : x ∈ hits f N) : (x : ℝ) / N ∈ unitSeg :=
  ⟨div_nonneg (Nat.cast_nonneg _) hN.le,
    (div_le_one hN).mpr ((mem_hits hN.le).mp hx).1⟩

/-- 物理坐标中的二倍有向面积。 -/
def twiceArea (f : ℝ → ℝ) (N : ℝ) (x y z : ℕ) : ℝ :=
  ((y : ℝ) - x) * (N * f (z / N) - N * f (y / N)) -
  ((z : ℝ) - y) * (N * f (y / N) - N * f (x / N))

private theorem area_eq_gap (f : ℝ → ℝ) {N : ℝ} (hN : 0 < N) {x y z : ℕ}
    (hxy : x < y) (hyz : y < z) :
    twiceArea f N x y z =
      ((y : ℝ) - x) * ((z : ℝ) - y) *
      ((f (z / N) - f (y / N)) / ((z : ℝ) / N - y / N) -
       (f (y / N) - f (x / N)) / ((y : ℝ) / N - x / N)) := by
  have h₁ : 0 < (y : ℝ) - x := sub_pos.mpr (by exact_mod_cast hxy)
  have h₂ : 0 < (z : ℝ) - y := sub_pos.mpr (by exact_mod_cast hyz)
  rw [← sub_div, ← sub_div]
  unfold twiceArea
  field_simp

/-- 严格凸性给出正的二倍面积，整数性将下界提升到 1。 -/
theorem one_le_twiceArea {f : ℝ → ℝ} {N : ℝ} (hN : 0 < N)
    (hf : StrictConvexOn ℝ unitSeg f) {x y z : ℕ}
    (hx : x ∈ hits f N) (hy : y ∈ hits f N) (hz : z ∈ hits f N)
    (hxy : x < y) (hyz : y < z) : 1 ≤ twiceArea f N x y z := by
  have h₁ : (x : ℝ) < y := by exact_mod_cast hxy
  have h₂ : (y : ℝ) < z := by exact_mod_cast hyz
  have hpos : 0 < twiceArea f N x y z := by
    rw [area_eq_gap f hN hxy hyz]
    apply mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))
    exact sub_pos.mpr (hf.slope_strict_mono_adjacent
      (hit_mem_unitSeg hN hx) (hit_mem_unitSeg hN hz)
      (div_lt_div_of_pos_right h₁ hN) (div_lt_div_of_pos_right h₂ hN))
  obtain ⟨u, hu⟩ := ((mem_hits hN.le).mp hx).2
  obtain ⟨v, hv⟩ := ((mem_hits hN.le).mp hy).2
  obtain ⟨w, hw⟩ := ((mem_hits hN.le).mp hz).2
  let d : ℤ := ((y : ℤ) - x) * (w - v) - ((z : ℤ) - y) * (v - u)
  have hd : twiceArea f N x y z = (d : ℝ) := by
    unfold twiceArea d
    rw [hu, hv, hw]
    push_cast
    rfl
  rw [hd] at hpos ⊢
  have hd' : 0 < d := by exact_mod_cast hpos
  exact_mod_cast (show 1 ≤ d by omega)

/-- 若 f'' 在原坐标区间 [x/N,z/N] 上不超过 K，则二倍面积至多为
`(z - x)^3 * K / (4*N)`。上界无需整数性。 -/
theorem twiceArea_le {f : ℝ → ℝ} {N K : ℝ} {k : ℕ} (hN : 0 < N)
    (hf : ContDiffOn ℝ k f unitSeg) (hk : 2 ≤ k) (hK : 0 ≤ K) {x y z : ℕ}
    (hxy : x < y) (hyz : y < z) (hz : (z : ℝ) ≤ N)
    (hc : ∀ t ∈ Icc ((x : ℝ) / N) ((z : ℝ) / N), jet 2 f t ≤ K) :
    twiceArea f N x y z ≤ ((z : ℝ) - x) ^ 3 * K / (4 * N) := by
  have h₁ : (x : ℝ) < y := by exact_mod_cast hxy
  have h₂ : (y : ℝ) < z := by exact_mod_cast hyz
  have ha := div_lt_div_of_pos_right h₁ hN
  have hb := div_lt_div_of_pos_right h₂ hN
  have hz' : (z : ℝ) / N ∈ unitSeg :=
    ⟨by positivity, (div_le_one hN).mpr hz⟩
  have hy' : (y : ℝ) / N ∈ unitSeg := ⟨by positivity, hb.le.trans hz'.2⟩
  have hx' : (x : ℝ) / N ∈ unitSeg := ⟨by positivity, ha.le.trans hy'.2⟩
  obtain ⟨a, hax, had⟩ := jet_mean_value hf (n := 0) (by omega) hx' hy' ha
  obtain ⟨b, hbx, hbd⟩ := jet_mean_value hf (n := 0) (by omega) hy' hz' hb
  have hab := hax.2.trans hbx.1
  have ha' : a ∈ unitSeg := Icc_subset_Icc hx'.1 hy'.2 (Ioo_subset_Icc_self hax)
  have hb' : b ∈ unitSeg := Icc_subset_Icc hy'.1 hz'.2 (Ioo_subset_Icc_self hbx)
  obtain ⟨c, hcx, hcd⟩ := jet_mean_value hf (n := 1) (by omega) ha' hb' hab
  have hcd' : jet 1 f b - jet 1 f a ≤ K * (((z : ℝ) - x) / N) := by
    rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp hcd, sub_div]
    exact mul_le_mul (hc c ⟨(hax.1.trans hcx.1).le, (hcx.2.trans hbx.2).le⟩)
      (sub_le_sub hbx.2.le hax.1.le) (sub_pos.mpr hab).le hK
  simp only [jet, iteratedDerivWithin_zero] at had hbd
  rw [area_eq_gap f hN hxy hyz, ← had, ← hbd]
  have hprod : ((y : ℝ) - x) * ((z : ℝ) - y) ≤ ((z : ℝ) - x) ^ 2 / 4 := by
    nlinarith only [sq_nonneg (((y : ℝ) - x) - ((z : ℝ) - y))]
  have hspan := sub_pos.mpr (h₁.trans h₂)
  calc
    _ ≤ ((y : ℝ) - x) * ((z : ℝ) - y) * (K * (((z : ℝ) - x) / N)) :=
      mul_le_mul_of_nonneg_left hcd' (mul_nonneg (sub_pos.mpr h₁).le (sub_pos.mpr h₂).le)
    _ ≤ ((z : ℝ) - x) ^ 2 / 4 * (K * (((z : ℝ) - x) / N)) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = _ := by ring

/-- §2.1 的三点不等式。 -/
theorem triangle_area {f : ℝ → ℝ} {B N K : ℝ} {k : ℕ} (hN : 0 < N)
    (hf : Regular k B f) (hk : 2 ≤ k) (hK : 0 ≤ K) {x y z : ℕ}
    (hx : x ∈ hits f N) (hy : y ∈ hits f N) (hz : z ∈ hits f N)
    (hxy : x < y) (hyz : y < z)
    (hc : ∀ t ∈ Icc ((x : ℝ) / N) ((z : ℝ) / N), jet 2 f t ≤ K) :
    1 ≤ ((z : ℝ) - x) ^ 3 * K / (4 * N) :=
  (one_le_twiceArea hN hf.1 hx hy hz hxy hyz).trans
    (twiceArea_le hN hf.2.1 hk hK hxy hyz ((mem_hits hN.le).mp hz).1 hc)

/-- 三点跨度至少 D，则每隔一个点前进至少 D。 -/
theorem card_le_of_triple_spacing (s : Finset ℕ) {N D : ℝ}
    (hN : 0 ≤ N) (hD : 0 < D) (hs : ∀ x ∈ s, (x : ℝ) ≤ N)
    (hgap : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → D ≤ (z : ℝ) - x) :
    (s.card : ℝ) ≤ 2 * (N / D + 1) := by
  let v : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have hmem (i : Fin s.card) : v i ∈ s := s.orderEmbOfFin_mem rfl i
  have aux (n : ℕ) (hn : n < s.card) :
      (n : ℝ) * D ≤ 2 * v ⟨n, hn⟩ + D := by
    induction n using Nat.twoStepInduction with
    | zero => simp only [Nat.cast_zero, zero_mul]; positivity
    | one =>
      simp only [Nat.cast_one, one_mul]
      exact le_add_of_nonneg_left (by positivity)
    | more n ih _ =>
      have hn₀ : n < s.card := by omega
      have hn₁ : n + 1 < s.card := by omega
      have h := hgap _ (hmem ⟨n, hn₀⟩) _ (hmem ⟨n + 1, hn₁⟩) _ (hmem ⟨n + 2, hn⟩)
        (v.strictMono (Fin.mk_lt_mk.mpr (by omega)))
        (v.strictMono (Fin.mk_lt_mk.mpr (by omega)))
      push_cast
      linarith only [ih hn₀, h]
  rcases Nat.eq_zero_or_pos s.card with he | hp
  · rw [he, Nat.cast_zero]; positivity
  have hi : s.card - 1 < s.card := by omega
  have h := aux _ hi
  rw [Nat.cast_sub hp, Nat.cast_one] at h
  have h' := hs _ (hmem ⟨s.card - 1, hi⟩)
  field_simp
  linarith only [h, h']

/-- 二阶导数的 Lipschitz 界，用于低曲率组及后续的斜率计数。 -/
theorem jet_two_lipschitz {f : ℝ → ℝ} {B : ℝ} {k : ℕ}
    (hf : Regular k B f) (hk : 3 ≤ k)
    {x y : ℝ} (hx : x ∈ unitSeg) (hy : y ∈ unitSeg) :
    |jet 2 f y - jet 2 f x| ≤ B * |y - x| := by
  have hd : DifferentiableOn ℝ (jet 2 f) unitSeg :=
    hf.2.1.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast (show 2 < k by omega)) (uniqueDiffOn_Icc zero_lt_one)
  have hbound : ∀ t ∈ unitSeg, ‖derivWithin (jet 2 f) unitSeg t‖ ≤ B := by
    intro t ht
    rw [Real.norm_eq_abs, jet, ← iteratedDerivWithin_succ]
    exact hf.2.2 3 hk t ht
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le hd hbound hx hy

/-- 只使用二阶正则性的经典 2/3 界，允许任意正实数 N 与 B。 -/
theorem count_two_thirds {f : ℝ → ℝ} {N B : ℝ} {k : ℕ}
    (hN : 0 < N) (hB : 0 < B) (hf : Regular k B f) (hk : 2 ≤ k) :
    (count f N : ℝ) ≤ 2 * (B ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) + 1) := by
  let D := (N / B) ^ (1 / 3 : ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hc : D ^ 3 = N / B := by
    unfold D
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have he : N / D = B ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) := by
    unfold D
    rw [Real.div_rpow hN.le hB.le, div_div_eq_mul_div,
      show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, Real.rpow_sub hN, Real.rpow_one]
    ring
  rw [← he]
  apply card_le_of_triple_spacing (hits f N) hN.le hD
    (fun _ hx => ((mem_hits hN.le).mp hx).1)
  intro x hx y hy z hz hxy hyz
  have ht := triangle_area hN hf hk hB.le hx hy hz hxy hyz (by
    intro t ht
    have hu := Icc_subset_Icc (hit_mem_unitSeg hN hx).1 (hit_mem_unitSeg hN hz).2 ht
    exact (le_abs_self _).trans (hf.2.2 2 hk t hu))
  have hs : 0 < (z : ℝ) - x := sub_pos.mpr (by exact_mod_cast hxy.trans hyz)
  by_contra! h
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h.le 3) hB.le
  rw [hc, div_mul_cancel₀ _ hB.ne'] at hh
  have ht' := (le_div_iff₀ (by positivity : 0 < 4 * N)).mp ht
  linarith only [ht', hh, hN]

/-- 第 2 节的经典估计，也可直接与主定理的量词接口比较。 -/
theorem uniform_two_thirds : UniformBound (Regular 2) (2 / 3) := by
  intro B hB ε hε
  have hb : 0 < B := zero_lt_one.trans_le hB
  refine ⟨2 * (B ^ (1 / 3 : ℝ) + 1), by positivity, ?_⟩
  intro f hf N hN
  have hn : 1 ≤ N := by linarith
  apply (count_two_thirds (zero_lt_one.trans_le hn) hb hf le_rfl).trans
  have h1 : 1 ≤ N ^ (2 / 3 : ℝ) := Real.one_le_rpow hn (by norm_num)
  calc
    _ ≤ 2 * (B ^ (1 / 3 : ℝ) + 1) * N ^ (2 / 3 : ℝ) := by linarith only [h1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
      (le_add_of_nonneg_right hε.le)) (by positivity)

/-- 仅需首点低曲率即可排除跨度不超过 √N 的三点组。 -/
theorem low_curvature_span {f : ℝ → ℝ} {N : ℝ} {k : ℕ} (hN : 0 < N)
    (hf : Regular k 1 f) (hk : 3 ≤ k) {x y z : ℕ}
    (hx : x ∈ hits f N) (hy : y ∈ hits f N) (hz : z ∈ hits f N)
    (hxy : x < y) (hyz : y < z)
    (hc : jet 2 f (x / N) ≤ 1 / Real.sqrt N) :
    Real.sqrt N < (z : ℝ) - x := by
  by_contra! hs
  have hsqrt := Real.sqrt_pos.mpr hN
  have hsqrt' := Real.sq_sqrt hN.le
  have hu : ∀ t ∈ Icc ((x : ℝ) / N) ((z : ℝ) / N), jet 2 f t ≤ 2 / Real.sqrt N := by
    intro t ht
    have hmem := Icc_subset_Icc (hit_mem_unitSeg hN hx).1 (hit_mem_unitSeg hN hz).2 ht
    have hl := jet_two_lipschitz hf hk (hit_mem_unitSeg hN hx) hmem
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hl
    have hd : t - x / N ≤ 1 / Real.sqrt N := by
      calc
        _ ≤ (z : ℝ) / N - x / N := sub_le_sub ht.2 le_rfl
        _ = ((z : ℝ) - x) / N := (sub_div _ _ _).symm
        _ ≤ Real.sqrt N / N := div_le_div_of_nonneg_right hs hN.le
        _ = _ := by field_simp; linarith
    rw [show 2 / Real.sqrt N = 1 / Real.sqrt N + 1 / Real.sqrt N by ring]
    linarith only [(le_abs_self _).trans hl, hc, hd]
  have ht := triangle_area hN hf (by omega) (by positivity) hx hy hz hxy hyz hu
  have hpos : 0 < (z : ℝ) - x := sub_pos.mpr (by exact_mod_cast hxy.trans hyz)
  have hu' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hs 3)
    (by positivity : 0 ≤ 2 / Real.sqrt N)
  have he : Real.sqrt N ^ 3 * (2 / Real.sqrt N) = 2 * N := by
    field_simp
    linarith
  rw [he] at hu'
  have ht' := (le_div_iff₀ (by positivity : 0 < 4 * N)).mp ht
  linarith only [ht', hu', hN]

/-- 低曲率格点的横坐标。 -/
def lowHits (f : ℝ → ℝ) (N : ℝ) : Finset ℕ :=
  (hits f N).filter fun x => jet 2 f (x / N) ≤ 1 / Real.sqrt N

/-- 引理 2.1，给出显式常数。 -/
theorem small_curvature {f : ℝ → ℝ} {N : ℝ} {k : ℕ} (hN : 0 < N)
    (hf : Regular k 1 f) (hk : 3 ≤ k) :
    ((lowHits f N).card : ℝ) ≤ 2 * (Real.sqrt N + 1) := by
  have h : ((lowHits f N).card : ℝ) ≤ 2 * (N / Real.sqrt N + 1) := by
    apply card_le_of_triple_spacing _ hN.le (Real.sqrt_pos.mpr hN)
    · intro x hx
      exact ((mem_hits hN.le).mp (Finset.mem_filter.mp hx).1).1
    intro x hx y hy z hz hxy hyz
    obtain ⟨hx', hc⟩ := Finset.mem_filter.mp hx
    exact (low_curvature_span hN hf hk hx' (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hz).1 hxy hyz hc).le
  rwa [Real.div_sqrt] at h

end ConvexGraph
