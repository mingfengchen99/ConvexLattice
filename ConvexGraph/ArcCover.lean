import ConvexGraph.ArcDomain

/-!
# §8. An open cover of the half-open interval

The overlapping intervals cover (-margin,1), and only immediate neighbours
can meet. This gives a common function agreeing locally with every chart.
-/

noncomputable section

namespace ConvexGraph.Endpoint

open Set Filter Topology

theorem cover {z : ℝ} (hz : z ∈ Ioo (-margin) 1) : ∃ i : ℕ, z ∈ cell i := by
  have hex : ∃ i : ℕ, z < upper i := by
    obtain ⟨i,hi⟩ := (X_limit.eventually (lt_mem_nhds hz.2)).exists
    have h : z < X (i+1) := lt_trans hi (X_strict (Nat.lt_succ_self i))
    exact ⟨i, h.trans_le (le_add_of_nonneg_right (by positivity))⟩
  classical
  let i := Nat.find hex
  refine ⟨i, ?_, Nat.find_spec hex⟩
  have hmin : ∀ j < i, upper j ≤ z :=
    fun j hj => le_of_not_gt (Nat.find_min hex hj)
  suffices h : ∀ k : ℕ, (∀ j < k, upper j ≤ z) → lower k < z from h i hmin
  intro k hk
  cases k with
  | zero => exact hz.1
  | succ k =>
    have hp := pow_pos (width_pos (k+1)) 2
    refine lt_of_lt_of_le ?_ (hk k (Nat.lt_succ_self k))
    rw [lower, upper]
    linarith

theorem neighbour {i j : ℕ} {t : ℝ} (hi : t ∈ cell i) (hj : t ∈ cell j)
    (hlt : i < j) : j = i + 1 := by
  have hx : X j < t := by
    refine lt_of_le_of_lt ?_ hj.1
    cases j with
    | zero => omega
    | succ j => rw [lower]; exact le_add_of_nonneg_right (by positivity)
  have hy := hi.2.trans (upper_lt i)
  have h := X_strict.lt_iff_lt.mp (hx.trans hy)
  omega

/-- Approaching the endpoint forces every possible chart index to infinity. -/
theorem tail_cells (n : ℕ) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ∃ i ≥ n, t ∈ cell i := by
  filter_upwards [Ioo_mem_nhdsLT (X_lt_one (n+2))] with t ht
  have h0 := X_strict (Nat.zero_lt_succ (n+1))
  rw [X_zero] at h0
  obtain ⟨i,hi⟩ := cover (show t ∈ Ioo (-margin) 1 from
    ⟨lt_trans (by linarith [margin_pos] : -margin < X (n+2)) ht.1,ht.2⟩)
  have hi' := X_strict.lt_iff_lt.mp (ht.1.trans (hi.2.trans (upper_lt i)))
  exact ⟨i, by omega, hi⟩

theorem glue (F : ℕ → ℝ → ℝ)
    (hmatch : ∀ i : ℕ, ∀ {t : ℝ}, t ∈ cell i → t ∈ cell (i+1) → F i t = F (i+1) t) :
    ∃ g : ℝ → ℝ, ∀ i : ℕ, ∀ {t : ℝ}, t ∈ cell i → g =ᶠ[𝓝 t] F i := by
  classical
  let g : ℝ → ℝ := fun t => if h : ∃ i, t ∈ cell i then F h.choose t else 0
  refine ⟨g, ?_⟩
  intro i t ht
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  have hex : ∃ j, z ∈ cell j := ⟨i,hz⟩
  change g z = F i z
  rw [show g z = F hex.choose z by simp only [g, dif_pos hex]]
  have aux (j : ℕ) (hj : z ∈ cell j) : F j z = F i z := by
    rcases lt_trichotomy j i with h|h|h
    · obtain rfl := neighbour hj hz h
      exact hmatch _ hj hz
    · rw [h]
    · obtain rfl := neighbour hz hj h
      exact (hmatch _ hz hj).symm
  exact aux _ hex.choose_spec

end ConvexGraph.Endpoint
