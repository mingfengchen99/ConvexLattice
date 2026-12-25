import ConvexGraph.CountingCurve
import ConvexGraph.Groups
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# §6.3 · 曲率、跨度、分母的三重二进分桶

通过自然数对数给每个元素指定唯一的半开区间。每层的损失都直接
用实数对数控制。最后将计数定理应用于实际的有序格点组。
-/

noncomputable section
namespace ConvexGraph.Counting

open Finset
variable {ι : Type*} {N H κ C : ℝ} {f : ℝ → ℝ}

/-- x ≥ 1 时的二进桶编号。 -/
def binIndex (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊

theorem bin_bounds {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ binIndex x ≤ x ∧ x < 2 * (2 : ℝ) ^ binIndex x := by
  have hn := (Nat.floor_pos.mpr hx).ne'
  have hl := (Nat.le_floor_iff (zero_le_one.trans hx)).mp (Nat.pow_log_le_self 2 hn)
  have hu := Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm _ (2 : ℝ)] at hl hu
  exact ⟨hl, hu⟩

/-- 允许最后一层只含上端点。 -/
def logLoss (N : ℝ) : ℝ := Real.log N / Real.log 2 + 1

theorem bin_count (hN : 1 ≤ N) : (↑(binIndex N + 1) : ℝ) ≤ logLoss N := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h := Real.log_le_log (by positivity) (bin_bounds hN).1
  rw [Real.log_pow] at h
  rw [Nat.cast_add, Nat.cast_one, logLoss]
  exact add_le_add_left ((le_div_iff₀ hp).mpr h) _

theorem logLoss_nonneg (hN : 1 ≤ N) : 0 ≤ logLoss N :=
  (Nat.cast_nonneg _).trans (bin_count hN)

/-- 对区间 [a,aN] 进行一次分桶。仅非空的桶需要验证上界。 -/
theorem card_le_dyadic (S : Finset ι) (v : ι → ℝ) {a : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (hC : 0 ≤ C)
    (hv : ∀ i ∈ S, a ≤ v i ∧ v i ≤ a * N)
    (hcount : ∀ T ⊆ S, T.Nonempty → ∀ u : ℝ, a ≤ u →
      (∀ i ∈ T, u ≤ v i ∧ v i < 2 * u) → (T.card : ℝ) ≤ C) :
    (S.card : ℝ) ≤ logLoss N * C := by
  let k (i : ι) := binIndex (v i / a)
  let bins := range (binIndex N + 1)
  have hk (i : ι) (hi : i ∈ S) : k i ∈ bins := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.log_mono_right (Nat.floor_mono ((div_le_iff₀ ha).mpr
      ((hv i hi).2.trans_eq (mul_comm a N))))
  have hb : (bins.card : ℝ) ≤ logLoss N := by
    unfold bins
    rw [card_range]
    exact bin_count hN
  refine le_trans (card_le_of_fibers S k bins hk ?_) (mul_le_mul_of_nonneg_right hb hC)
  intro b _
  rcases (S.filter fun i => k i = b).eq_empty_or_nonempty with h | h
  · simpa [h] using hC
  refine hcount _ (filter_subset _ _) h (2 ^ b * a)
    (le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))) ?_
  intro i hi
  obtain ⟨hi, hki⟩ := mem_filter.mp hi
  have hbin := bin_bounds ((one_le_div ha).mpr (hv i hi).1)
  rw [← hki, ← mul_assoc]
  exact ⟨(le_div_iff₀ ha).mp hbin.1, (div_lt_iff₀ ha).mp hbin.2⟩

/-- 一次完成三重求和。每个 (ρ,u) 曲率与跨度桶只需给出统一的 A,R，
并验证 AR ≤ 1 和该桶代入 §6.3 公式后的数值界 C。
在 §9 中仍可保留较大的 ρR。 -/
theorem count_curve_scales (S : Finset ι) (t h : ι → ℝ) (r s : ι → ℤ)
    (hf : Regular 3 1 f) (hN : 1 ≤ N) (hκ : 0 < κ) (hkN : 1 ≤ κ * N)
    (hH : H ≤ N) (hshort : H ≤ κ * N / 2) (hC : 0 ≤ C)
    (ht : ∀ i ∈ S, t i ∈ unitSeg)
    (curv : ∀ i ∈ S, κ ≤ jet 2 f (t i))
    (span : ∀ i ∈ S, 1 ≤ h i ∧ h i ≤ H)
    (denom : ∀ i ∈ S, 1 ≤ (r i : ℝ) ∧ (r i : ℝ) ≤ N)
    (spacing : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → min (h i) (h j) / N ≤ |t i - t j|)
    (scale : ∀ ρ u : ℝ, κ ≤ ρ → 1 ≤ u → u ≤ H →
      ∃ A R : ℝ, 0 ≤ A ∧ A * R ≤ 1 ∧
        52 * (1 + ρ * R) * (R + A / (ρ * (u / N) / 2)) ≤ C ∧
        ∀ i ∈ S, ρ ≤ jet 2 f (t i) → jet 2 f (t i) < 2 * ρ → u ≤ h i → h i < 2 * u →
          (r i : ℝ) ≤ R ∧ |(s i : ℝ) - (r i : ℝ) * jet 1 f (t i)| ≤ A) :
    (S.card : ℝ) ≤ logLoss N ^ 3 * C := by
  have hn := zero_lt_one.trans_le hN
  have hl := logLoss_nonneg hN
  rw [show logLoss N ^ 3 * C = logLoss N * (logLoss N * (logLoss N * C)) by ring]
  refine card_le_dyadic S (fun i => jet 2 f (t i)) hN hκ (by positivity) ?_ ?_
  · intro i hi
    exact ⟨curv i hi, (le_abs_self _).trans ((hf.2.2 2 (by decide) _ (ht i hi)).trans hkN)⟩
  intro T hT _ ρ hρ hcurv
  refine card_le_dyadic T h hN zero_lt_one (by positivity) ?_ ?_
  · intro i hi
    have hh := span i (hT hi)
    exact ⟨hh.1, by rw [one_mul]; exact hh.2.trans hH⟩
  intro U hU hUn u hu hspan
  have hUS := hU.trans hT
  obtain ⟨m, hm⟩ := hUn
  have huH := (hspan m hm).1.trans (span m (hUS hm)).2
  obtain ⟨A, R, hA, hAR, hval, hdir⟩ := scale ρ u hρ hu huH
  have hdir' (i : ι) (hi : i ∈ U) :=
    hdir i (hUS hi) (hcurv i (hU hi)).1 (hcurv i (hU hi)).2 (hspan i hi).1 (hspan i hi).2
  refine card_le_dyadic U (fun i => (r i : ℝ)) hN zero_lt_one hC ?_ ?_
  · intro i hi
    simpa using denom i (hUS hi)
  intro V hV hVn X hX hr
  obtain ⟨i₀, hi₀⟩ := hVn
  have hXR := (hr i₀ hi₀).1.trans (hdir' i₀ (hV hi₀)).1
  have huρ : u / N ≤ ρ / 2 := by
    rw [div_le_iff₀ hn]
    linarith only [huH, hshort, mul_le_mul_of_nonneg_right hρ hn.le]
  have hVS := hV.trans hUS
  apply le_trans _ hval
  exact count_curve_groups V t r s hf (div_pos (zero_lt_one.trans_le hu) hn)
    huρ hA hX hXR hAR (fun i hi => ht i (hVS hi))
    (fun i hi => ⟨(hcurv i (hU (hV hi))).1, (hcurv i (hU (hV hi))).2.le⟩)
    (fun i hi j hj hij =>
      (div_le_div_of_nonneg_right (le_min (hspan i (hV hi)).1 (hspan j (hV hj)).1)
        hn.le).trans (spacing i (hVS hi) j (hVS hj) hij))
    (fun i hi => ⟨(hr i hi).1, (hr i hi).2.le⟩)
    (fun i hi => (hdir' i (hV hi)).2)

/-- 实际方向条件。取 M = 常数 × N^η，可以同时使用 §5 与 §7 的分母界。
这里将 h² 或 Hh 统一放宽为 H²，斜率误差则保留 h²。 -/
def Directions (S : Finset ι) (f : ℝ → ℝ) (t h : ι → ℝ) (r s : ι → ℤ)
    (N H M : ℝ) : Prop :=
  ∀ i ∈ S, 1 ≤ (r i : ℝ) ∧ (r i : ℝ) * jet 2 f (t i) ≤ M * H ^ 2 / N ∧
    |(s i : ℝ) - (r i : ℝ) * jet 1 f (t i)| ≤ M * jet 2 f (t i) * h i ^ 2 / N

/-- §6 与 §7 的统一求和。所需的小量条件是 4MH²/N ≤ 1 和 2H ≤ κN。 -/
theorem count_scales_bv (S : Finset ι) (t h : ι → ℝ) (r s : ι → ℤ)
    {M : ℝ} (hf : Regular 3 1 f) (hN : 1 ≤ N) (hκ : 0 < κ) (hkN : 1 ≤ κ * N)
    (hH : H ≤ N) (hshort : H ≤ κ * N / 2) (hH0 : 0 ≤ H) (hM : 0 ≤ M)
    (hsmall : 4 * (M * H ^ 2 / N) ≤ 1)
    (ht : ∀ i ∈ S, t i ∈ unitSeg)
    (curv : ∀ i ∈ S, κ ≤ jet 2 f (t i))
    (span : ∀ i ∈ S, 1 ≤ h i ∧ h i ≤ H)
    (spacing : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → min (h i) (h j) / N ≤ |t i - t j|)
    (directions : Directions S f t h r s N H M) :
    (S.card : ℝ) ≤ logLoss N ^ 3 * (1768 * M * H) := by
  have hn := zero_lt_one.trans_le hN
  let Ω := M * H ^ 2 / N
  have hΩ : 0 ≤ Ω := by unfold Ω; positivity
  have hΩ' : Ω ≤ 1 := by unfold Ω; linarith only [hsmall]
  refine count_curve_scales S t h r s hf hN hκ hkN hH hshort (by positivity)
    ht curv span ?_ spacing ?_
  · intro i hi
    obtain ⟨hr, hd, _⟩ := directions i hi
    refine ⟨hr, ?_⟩
    apply le_of_mul_le_mul_right _ hκ
    calc
      _ ≤ (r i : ℝ) * jet 2 f (t i) := mul_le_mul_of_nonneg_left (curv i hi)
        (zero_le_one.trans hr)
      _ ≤ Ω := hd
      _ ≤ N * κ := by rw [mul_comm]; exact hΩ'.trans hkN
  intro ρ u hρ hu huH
  have hρ' := hκ.trans_le hρ
  have hu' := zero_lt_one.trans_le hu
  let A := 8 * M * ρ * u ^ 2 / N
  let R := Ω / ρ
  have hA : 0 ≤ A := by unfold A; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hρR : ρ * R = Ω := mul_div_cancel₀ _ hρ'.ne'
  refine ⟨A, R, hA, ?_, ?_, ?_⟩
  · have hbound : A ≤ 8 * ρ * Ω := by
      calc
        _ ≤ 8 * M * ρ * H ^ 2 / N :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu'.le huH 2) (by positivity)) hn.le
        _ = _ := by unfold Ω; ring
    calc
      _ ≤ (8 * ρ * Ω) * R := mul_le_mul_of_nonneg_right hbound hR
      _ = 8 * Ω * Ω := by rw [show 8 * ρ * Ω * R = 8 * Ω * (ρ * R) by ring, hρR]
      _ ≤ 1 := by
        change 4 * Ω ≤ 1 at hsmall
        nlinarith only [hsmall, mul_le_mul_of_nonneg_right hsmall hΩ]
  · have hR' : R ≤ M * H := by
      have hhρ : H ≤ ρ * N := by
        linarith only [hshort, mul_le_mul_of_nonneg_right hρ hn.le, hH0]
      rw [show R = M * H ^ 2 / N / ρ from rfl, div_le_iff₀ hρ', div_le_iff₀ hn]
      linarith only [mul_le_mul_of_nonneg_left hhρ (by positivity : 0 ≤ M * H)]
    have he : A / (ρ * (u / N) / 2) = 16 * M * u := by unfold A; field_simp; ring
    rw [hρR, he]
    calc
      _ ≤ 52 * (1 + 1) * (M * H + 16 * M * H) := by gcongr
      _ = _ := by ring
  · intro i hi hci hci' _ hhi
    obtain ⟨hr, hd, he⟩ := directions i hi
    refine ⟨(le_div_iff₀ hρ').mpr ?_, he.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_left hci (zero_le_one.trans hr)).trans hd
    have hh := zero_le_one.trans (span i hi).1
    have hci0 := hρ'.le.trans hci
    calc
      _ ≤ M * (2 * ρ) * (2 * u) ^ 2 / N := by gcongr
      _ = _ := by unfold A; ring

open Groups

/-- §6 和 §7 的计数结论。S 是满足方向估计的短组集合。
允许舍弃至多 N/H 个短组以处理 BV 情形。 -/
theorem count_from_directions {L : ℕ} {M : ℝ} (hf : Regular 3 1 f)
    (hN : 1 ≤ N) (hL : 3 ≤ L) (hH : 0 < H) (hshort : H ≤ Real.sqrt N / 2)
    (hM : 0 ≤ M) (hsmall : 4 * (M * H ^ 2 / N) ≤ 1)
    (S : Finset (Index (hits f N) L)) (r s : Index (hits f N) L → ℤ)
    (hS : S ⊆ short (hits f N) L H)
    (hbad : ((short (hits f N) L H \ S).card : ℝ) ≤ N / H)
    (directions : Directions S f (param (hits f N) L N) (Groups.span (hits f N) L)
      r s N H M) :
    (count f N : ℝ) ≤ L * (logLoss N ^ 3 * (1768 * M * H) + 2 * (N / H) + 1) := by
  have hn := zero_lt_one.trans_le hN
  have hsqrt := Real.sqrt_pos.mpr hn
  have hsqrt1 : 1 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by simpa using hN)
  have he : 1 / Real.sqrt N * N = Real.sqrt N := by
    rw [div_mul_eq_mul_div, one_mul, Real.div_sqrt]
  have hHN : H ≤ N := by
    have hh := Real.sq_sqrt hn.le
    nlinarith only [hh, hsqrt1, hshort]
  have hs : (S.card : ℝ) ≤ logLoss N ^ 3 * (1768 * M * H) :=
    count_scales_bv S _ _ r s hf hN (div_pos zero_lt_one hsqrt)
      (by rw [he]; exact hsqrt1) hHN (by rw [he]; exact hshort) hH.le hM hsmall
      (fun i _ => param_mem hn i)
      (fun _ hi => (short_curvature hn hL (by linarith only [hshort, hsqrt]) hf (hS hi)).le)
      (fun i hi => ⟨span_ge_one (by omega) i, (mem_filter.mp (hS hi)).2⟩)
      (fun _ _ _ _ hij => param_spacing hn hij) directions
  have hsum : ((short (hits f N) L H \ S).card : ℝ) + S.card = (short (hits f N) L H).card :=
    by exact_mod_cast card_sdiff_add_card_eq_card hS
  have htotal := card_le_short (S := hits f N) (L := L) (by omega) hn.le hH
    (fun _ hx => ((mem_hits hn.le).mp hx).1)
  apply htotal.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [hsum, hs, hbad]

/-- 吸收三次对数损失的常数。 -/
def logConstant (x : ℝ) : ℝ := (1 / (x / 3) / Real.log 2 + 1) ^ 3

theorem logConstant_pos {x : ℝ} (hx : 0 < x) : 0 < logConstant x := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold logConstant
  positivity

theorem logLoss_cube_le {x : ℝ} (hN : 1 ≤ N) (hx : 0 < x) :
    logLoss N ^ 3 ≤ logConstant x * N ^ x := by
  have hn := zero_le_one.trans hN
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have he : 0 < x / 3 := by positivity
  have hl : logLoss N ≤ (1 / (x / 3) / Real.log 2 + 1) * N ^ (x / 3) := by
    calc
      _ ≤ N ^ (x / 3) / (x / 3) / Real.log 2 + N ^ (x / 3) :=
        add_le_add (div_le_div_of_nonneg_right (Real.log_le_rpow_div hn he) hp.le)
          (Real.one_le_rpow hN he.le)
      _ = _ := by ring
  apply (pow_le_pow_left₀ (logLoss_nonneg hN) hl 3).trans_eq
  rw [mul_pow, ← Real.rpow_mul_natCast hn, show x / 3 * ((3 : ℕ) : ℝ) = x by norm_num]
  rfl

/-- 取论文尺度 H = N^(1/2−τ), M = C N^η。由方向估计推出带显式常数的
N^(1/2+τ) 界。常数不依赖 f、N 或所选整数方向。 -/
theorem count_power_of_directions {L : ℕ} {τ η : ℝ} (hf : Regular 3 1 f)
    (hN : 1 ≤ N) (hL : 3 ≤ L) (hη : 0 ≤ η) (hτη : η < τ)
    (hC : 0 ≤ C) (hdef : H = N ^ (1 / 2 - τ))
    (hshort : H ≤ Real.sqrt N / 2)
    (hsmall : 4 * (C * N ^ η * H ^ 2 / N) ≤ 1)
    (S : Finset (Index (hits f N) L)) (r s : Index (hits f N) L → ℤ)
    (hS : S ⊆ short (hits f N) L H)
    (hbad : ((short (hits f N) L H \ S).card : ℝ) ≤ N / H)
    (directions : Directions S f (param (hits f N) L N) (Groups.span (hits f N) L)
      r s N H (C * N ^ η)) :
    (count f N : ℝ) ≤ (L * (1768 * C * logConstant (τ - η) + 3)) * N ^ (1 / 2 + τ) := by
  have hn := zero_lt_one.trans_le hN
  have hH : 0 < H := hdef.symm ▸ Real.rpow_pos_of_pos hn _
  have hx := sub_pos.mpr hτη
  have hK := logConstant_pos hx
  have hτ := hη.trans hτη.le
  have he : N / H = N ^ (1 / 2 + τ) := by
    rw [hdef, show (1 / 2 + τ) = 1 - (1 / 2 - τ) by ring, Real.rpow_sub hn 1 (1 / 2 - τ), Real.rpow_one]
  have hprod : N ^ (τ - η) * N ^ η * H = N ^ (1 / 2 : ℝ) := by
    rw [hdef, ← Real.rpow_add hn, ← Real.rpow_add hn,
      show τ - η + η + (1 / 2 - τ) = 1 / 2 by ring]
  have hbound : logLoss N ^ 3 * (1768 * (C * N ^ η) * H) ≤
      1768 * C * logConstant (τ - η) * N ^ (1 / 2 + τ) := by
    calc
      _ ≤ (logConstant (τ - η) * N ^ (τ - η)) * (1768 * (C * N ^ η) * H) :=
        mul_le_mul_of_nonneg_right (logLoss_cube_le hN hx) (by positivity)
      _ = 1768 * C * logConstant (τ - η) * (N ^ (τ - η) * N ^ η * H) := by ring
      _ ≤ _ := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN (le_add_of_nonneg_right hτ)) (by positivity)
  have h1 : 1 ≤ N ^ (1 / 2 + τ) := Real.one_le_rpow hN (by positivity)
  apply (count_from_directions hf hN hL hH hshort (by positivity) hsmall
    S r s hS hbad directions).trans
  rw [he, mul_assoc (L : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [h1, hbound]

/-- 两个小量条件共用的显式阈值。 -/
def scaleThreshold (C τ : ℝ) : ℝ := (max 2 (4 * C)) ^ τ⁻¹

/-- 只要 N 过阈值，便有 2 ≤ N^τ 且 4C N^η ≤ N^(2τ)。 -/
theorem scale_conditions {τ η : ℝ} (hN : 1 ≤ N) (hη : 0 ≤ η) (hτη : η < τ)
    (hbig : scaleThreshold C τ ≤ N) :
    N ^ (1 / 2 - τ) ≤ Real.sqrt N / 2 ∧
    4 * (C * N ^ η * (N ^ (1 / 2 - τ)) ^ 2 / N) ≤ 1 := by
  have hn := zero_lt_one.trans_le hN
  have hτ := hη.trans_lt hτη
  have h0 : 0 ≤ max 2 (4 * C) := le_max_of_le_left (by norm_num)
  have he : max 2 (4 * C) ≤ N ^ τ := by
    unfold scaleThreshold at hbig
    have := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hbig hτ.le
    rwa [Real.rpow_inv_rpow h0 hτ.ne'] at this
  obtain ⟨h₂, h₄⟩ := max_le_iff.mp he
  have hpow : 0 < N ^ τ := by positivity
  have hprod := mul_le_mul h₄ (Real.rpow_le_rpow_of_exponent_le hN hτη.le)
    (by positivity) hpow.le
  rw [Real.rpow_sub hn, ← Real.sqrt_eq_rpow]
  constructor
  · exact div_le_div_of_nonneg_left (Real.sqrt_nonneg N) (by norm_num) h₂
  · rw [div_pow, Real.sq_sqrt hn.le]
    field_simp
    linarith only [hprod]

/-- §5 的方向结论允许在少数坏组上失败。此处无需任何计数结论作为前提。 -/
def HasGoodDirections (f : ℝ → ℝ) (N : ℝ) (L : ℕ) (τ η C : ℝ) : Prop :=
  let H := N ^ (1 / 2 - τ)
  ∃ (S : Finset (Index (hits f N) L)) (r s : Index (hits f N) L → ℤ),
    S ⊆ short (hits f N) L H ∧ ((short (hits f N) L H \ S).card : ℝ) ≤ N / H ∧
    Directions S f (param (hits f N) L N) (Groups.span (hits f N) L) r s N H (C * N ^ η)

/-- §6 的统一结论。方向与坏组的假设只需对 N ≥ N₀ 成立。
常数先于 f 和 N 选定，小 N 自动由平凡界处理。 -/
theorem uniform_count_of_directions {L : ℕ} {τ η : ℝ} (N₀ : ℝ) (hL : 3 ≤ L)
    (hη : 0 ≤ η) (hτη : η < τ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → ℝ, Regular 3 1 f → ∀ N : ℝ, 2 ≤ N →
      (N₀ ≤ N → HasGoodDirections f N L τ η C) →
      (count f N : ℝ) ≤ K * N ^ (1 / 2 + τ) := by
  let T := max N₀ (scaleThreshold C τ)
  let A := (L : ℝ) * (1768 * C * logConstant (τ - η) + 3)
  have ht : 0 ≤ T := by
    apply le_max_of_le_right
    exact Real.rpow_nonneg (le_max_of_le_left (by norm_num)) _
  refine ⟨max (T + 1) A, lt_max_of_lt_left (by positivity), ?_⟩
  intro f hf N hN hdir
  have hn : 1 ≤ N := by linarith
  have hτ := hη.trans_lt hτη
  rcases le_total T N with hbig | hsmall
  · obtain ⟨h₀, h₁⟩ := max_le_iff.mp hbig
    obtain ⟨hH, hM⟩ := scale_conditions hn hη hτη h₁
    obtain ⟨S, r, s, hS, hbad, hd⟩ := hdir h₀
    exact (count_power_of_directions hf hn hL hη hτη hC rfl hH hM S r s hS hbad hd).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ A) (by positivity))
  · have hh : (count f N : ℝ) ≤ (⌊N⌋₊ : ℝ) + 1 := by exact_mod_cast count_le f N
    have he := (Nat.floor_le (zero_le_one.trans hn)).trans hsmall
    have hp : 1 ≤ N ^ (1 / 2 + τ) := Real.one_le_rpow hn (by positivity)
    apply (hh.trans (add_le_add_left he 1)).trans
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ T + 1) hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ A) (by positivity))

end ConvexGraph.Counting
