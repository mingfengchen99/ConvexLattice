import ConvexGraph.Basic

/-!
# §8.3. 有限条抛物线弧上的格点下界

在第 i 条弧上写 L uᵢ = 4 n，取 L t = n, …, 3 n − 1。
这些参数位于保留的闭子弧内，给出 2 n 个不同的整数横坐标。
按弧的右端点依次累计，保证相邻两弧的贡献不重复。
-/

noncomputable section

namespace ConvexGraph.Endpoint

/-- 以弧的左端点为原点的水平位移。 -/
def arcX (u t : ℝ) : ℝ := t * (2*u + t)

private def leftHits (f : ℝ → ℝ) (L x : ℝ) :=
  (hits f (L^2)).filter fun k : ℕ => (k : ℝ) / L^2 ≤ x

private theorem count_one_arc {f : ℝ → ℝ} {x y u a L : ℝ}
    (hL : 0 < L) (hu : 0 < u) (hend : x + 3*u^2 ≤ 1)
    {X n : ℕ} {Y A : ℤ} (hx : L^2*x = X) (hy : L^2*y = Y)
    (hLu : L*u = 4*n) (hLa : L*a = A)
    (hf : ∀ t : ℝ, u/4 ≤ t → t ≤ 3*u/4 → f (x + arcX u t) = y - a*t) :
    ((leftHits f L x).card : ℝ) + L/2*u ≤ (leftHits f L (x + 3*u^2)).card := by
  let S := leftHits f L (x + 3*u^2)
  let p := fun k : ℕ => (k : ℝ) / L^2 ≤ x
  have hold : (leftHits f L x).card ≤ (S.filter p).card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hit, hle⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hit, hle.trans (le_add_of_nonneg_right (by positivity))⟩, hle⟩
  let g := fun k : ℕ => X + (n+k)*(8*n + (n+k))
  have hg : StrictMono g := by
    intro i j hij
    exact Nat.add_lt_add_left (mul_lt_mul_of_nonneg
      (Nat.add_lt_add_left hij n) (Nat.add_lt_add_left (Nat.add_lt_add_left hij n) (8*n))
      (Nat.zero_le _) (Nat.zero_le _)) X
  have hnew : 2*n ≤ (S.filter fun k => ¬ p k).card := by
    rw [← Finset.card_range (2*n)]
    refine Finset.card_le_card_of_injOn g ?_ hg.injective.injOn
    intro k hk
    have hk' : (k : ℝ) < 2*(n : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    let t := ((n : ℝ) + k) / L
    have ht : L*t = (n : ℝ) + k := mul_div_cancel₀ _ hL.ne'
    have h₁ : u/4 ≤ t := by
      apply le_of_mul_le_mul_left _ hL
      linarith
    have h₂ : t ≤ 3*u/4 := by
      apply le_of_mul_le_mul_left _ hL
      linarith
    have htpos : 0 < t := by linarith
    have hlo : x < x + arcX u t := lt_add_of_pos_right _ (by unfold arcX; positivity)
    have hhi : x + arcX u t ≤ x + 3*u^2 := by
      unfold arcX
      nlinarith [mul_nonneg (show 0 ≤ u - t by linarith) (show 0 ≤ 3*u + t by positivity)]
    have he : (g k : ℝ) / L^2 = x + arcX u t := by
      rw [div_eq_iff (by positivity : L^2 ≠ 0)]
      calc
        _ = L^2*x + (L*t) * (2*(L*u) + L*t) := by
          rw [hx, ht, hLu]
          unfold g
          push_cast
          ring
        _ = _ := by unfold arcX; ring
    have hm : g k ∈ hits f (L^2) := by
      rw [mem_hits (by positivity), he, hf t h₁ h₂]
      refine ⟨?_, Y - A * (n + (k : ℤ)), ?_⟩
      · exact (div_le_one (by positivity : 0 < L^2)).mp (he.le.trans (hhi.trans hend))
      calc
        _ = L^2*y - (L*a)*(L*t) := by ring
        _ = _ := by rw [hy, hLa, ht]; push_cast; rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm, he.le.trans hhi⟩,
      (hlo.trans_eq he.symm).not_ge⟩
  have hc : (leftHits f L x).card + 2*n ≤ S.card :=
    (Nat.add_le_add hold hnew).trans_eq (Finset.card_filter_add_card_filter_not p)
  rw [show L/2*u = ((2*n : ℕ) : ℝ) by push_cast; linarith]
  exact_mod_cast hc

/-- §8.3. 在尺度 N = L² 上，每条保留下来的子弧至少贡献 L uᵢ/2 个格点。 -/
theorem count_arcs {f : ℝ → ℝ} {m : ℕ} (x y u a : ℕ → ℝ) {L : ℝ}
    (hL : 0 < L) (hx : x 0 = 0) (hy : y 0 = 0)
    (hu : ∀ i < m, 0 < u i)
    (hxstep : ∀ i < m, x (i+1) = x i + 3*(u i)^2)
    (hystep : ∀ i < m, y (i+1) = y i - a i * u i)
    (hend : x m ≤ 1)
    (hLu : ∀ i < m, ∃ n : ℕ, L*u i = 4*n)
    (hLa : ∀ i < m, ∃ n : ℤ, L*a i = (n : ℝ))
    (hf : ∀ i < m, ∀ t : ℝ, u i/4 ≤ t → t ≤ 3*u i/4 →
      f (x i + arcX (u i) t) = y i - a i*t) :
    L/2 * (∑ i ∈ Finset.range m, u i) ≤ (count f (L^2) : ℝ) := by
  have aux (i : ℕ) (hi : i ≤ m) (hend' : x i ≤ 1) :
      ∃ (X : ℕ) (Y : ℤ), L^2*x i = X ∧ L^2*y i = Y ∧
        L/2 * (∑ j ∈ Finset.range i, u j) ≤ (leftHits f L (x i)).card := by
    induction i with
    | zero => exact ⟨0, 0, by simp [hx], by simp [hy], by simp⟩
    | succ i ih =>
      have hi' : i < m := hi
      rw [hxstep i hi'] at hend' ⊢
      obtain ⟨X, Y, hX, hY, hc⟩ := ih hi'.le
        ((le_add_of_nonneg_right (by positivity)).trans hend')
      obtain ⟨n, hn⟩ := hLu i hi'
      obtain ⟨A, hA⟩ := hLa i hi'
      refine ⟨X + 3*(4*n)^2, Y - A*(4*n), ?_, ?_, ?_⟩
      · calc
          _ = L^2*x i + 3*(L*u i)^2 := by ring
          _ = _ := by rw [hX, hn]; push_cast; rfl
      · rw [hystep i hi']
        calc
          _ = L^2*y i - (L*a i)*(L*u i) := by ring
          _ = _ := by rw [hY, hA, hn]; push_cast; rfl
      rw [Finset.sum_range_succ, mul_add]
      exact (add_le_add_left hc _).trans
        (count_one_arc hL (hu i hi') hend' hX hY hn hA (hf i hi'))
  obtain ⟨_, _, _, _, h⟩ := aux m le_rfl hend
  exact h.trans (Nat.cast_le.mpr (Finset.card_filter_le _ _))

end ConvexGraph.Endpoint
