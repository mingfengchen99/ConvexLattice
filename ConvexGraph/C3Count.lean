import ConvexGraph.CountingScales

/-!
# §9. Counting with three derivatives

The denominator bound is the minimum of a uniform bound and a bound
inversely proportional to the curvature. The former controls the term
R in §6, while the latter controls both ρR and the product AR.
-/

namespace ConvexGraph.Counting

open Finset Groups

/-- All short groups enter the count in the C³ case. The factor ρR can
grow with N, and is bounded here by M times the seventh root of N. -/
theorem count_c3_directions {L : ℕ} {f : ℝ → ℝ} {M N H : ℝ}
    (hf : Regular 3 1 f) (hN : 1 ≤ N) (hL : 3 ≤ L) (hH : 0 < H)
    (hshort : H ≤ Real.sqrt N / 2) (hM : 1 ≤ M) (hMH : M * H ≤ N)
    (hsmall : 8 * M ^ 2 * H ^ 2 * N ^ (1 / 7 : ℝ) / N ≤ 1)
    (hd : ∀ i ∈ short (hits f N) L H,
      let t := param (hits f N) L N i
      let h := Groups.span (hits f N) L i
      ∃ r s : ℤ, 1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ M * H ∧
        (r : ℝ) * jet 2 f t ≤ M * N ^ (1 / 7 : ℝ) ∧
        |(s : ℝ) - (r : ℝ) * jet 1 f t| ≤ M * jet 2 f t * h ^ 2 / N) :
    (count f N : ℝ) ≤ L * (logLoss N ^ 3 * (1768 * M ^ 2 * N ^ (1 / 7 : ℝ) * H) +
      N / H + 1) := by
  dsimp only at hd
  choose! r s hrs using hd
  have hn := zero_lt_one.trans_le hN
  have hm := zero_lt_one.trans_le hM
  have hsqrt := Real.sqrt_pos.mpr hn
  have hsqrt1 : 1 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by simpa using hN)
  have he : 1 / Real.sqrt N * N = Real.sqrt N := by
    rw [div_mul_eq_mul_div, one_mul, Real.div_sqrt]
  have hHN := (le_mul_of_one_le_left hH.le hM).trans hMH
  have htotal := card_le_short (S := hits f N) (L := L) (by omega) hn.le hH
    (fun _ hx => ((mem_hits hn.le).mp hx).1)
  apply htotal.trans
  refine mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left ?_ _) _) (Nat.cast_nonneg _)
  refine count_curve_scales (short (hits f N) L H) (param (hits f N) L N)
    (Groups.span (hits f N) L) r s hf hN (div_pos zero_lt_one hsqrt)
    (by rw [he]; exact hsqrt1) hHN (by rw [he]; exact hshort) (by positivity)
    (fun i _ => param_mem hn i)
    (fun _ hi => (short_curvature hn hL (by linarith only [hshort, hsqrt]) hf hi).le)
    (fun i hi => ⟨span_ge_one (by omega) i, (mem_filter.mp hi).2⟩)
    (fun i hi => ⟨(hrs i hi).1, (hrs i hi).2.1.trans hMH⟩)
    (fun _ _ _ _ hij => param_spacing hn hij) ?_
  intro ρ u hρ hu huH
  have hp := (div_pos zero_lt_one hsqrt).trans_le hρ
  have hu' := zero_lt_one.trans_le hu
  let Ω := M * N ^ (1 / 7 : ℝ)
  let A := 8 * M * ρ * u ^ 2 / N
  let R := min (M * H) (Ω / ρ)
  have hΩ : 1 ≤ Ω := one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow hN (by norm_num))
  have hΩ' := zero_lt_one.trans_le hΩ
  have hA : 0 ≤ A := by unfold A; positivity
  have hR : 0 ≤ R := le_min (by positivity) (by positivity)
  have hR' : R ≤ M * H := min_le_left _ _
  have hρR : ρ * R ≤ Ω := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨A, R, hA, ?_, ?_, ?_⟩
  · calc
      _ = 8 * M * (ρ * R) * u ^ 2 / N := by unfold A; ring
      _ ≤ 8 * M * Ω * H ^ 2 / N := by gcongr
      _ = 8 * M ^ 2 * H ^ 2 * N ^ (1 / 7 : ℝ) / N := by unfold Ω; ring
      _ ≤ 1 := hsmall
  · have hg : A / (ρ * (u / N) / 2) = 16 * M * u := by unfold A; field_simp; ring
    rw [hg]
    calc
      _ ≤ 52 * (Ω + Ω) * (M * H + 16 * M * H) := by gcongr
      _ = _ := by unfold Ω; ring
  · intro i hi hci hci' _ hhi
    obtain ⟨hr, hrH, hrκ, herr⟩ := hrs i hi
    refine ⟨le_min hrH ((le_div_iff₀ hp).mpr ?_), herr.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_left hci (zero_le_one.trans hr)).trans hrκ
    have hh := zero_le_one.trans (span_ge_one (by omega) i)
    have hci0 := hp.le.trans hci
    calc
      _ ≤ M * (2 * ρ) * (2 * u) ^ 2 / N := by gcongr
      _ = _ := by unfold A; ring

end ConvexGraph.Counting
