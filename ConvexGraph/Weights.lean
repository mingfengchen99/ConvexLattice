import ConvexGraph.Adapted
import ConvexGraph.Degrees

/-! # §3.2  Exponent sums of the adapted basis. -/

open ConvexGraph.Adapted

namespace ConvexGraph.Packing

theorem sum_by_degree (d : ℕ) (f : ℕ → ℕ) :
    (∑ i : Idx d, f i.val.1) =
      ∑ n ∈ Finset.range (d+1), ∑ i ∈ Finset.range (n+1), f i := by
  rw [← (idxEquiv d).symm.sum_comp (fun i => f i.val.1), Fintype.sum_sigma]
  change (∑ n : Fin (d+1), ∑ i : Fin (n.val+1), f i.val) = _
  simp_rw [Fin.sum_univ_eq_sum_range f]
  exact Fin.sum_univ_eq_sum_range (fun n => ∑ i ∈ Finset.range (n+1), f i) (d+1)

theorem sum_x (d : ℕ) : (∑ i : Idx d, i.val.1) = wt d := by
  rw [sum_by_degree d (fun i => i)]
  induction d with
  | zero => simp [wt]
  | succ d ih =>
    rw [Finset.sum_range_succ _ (d+1), ih, wt_succ, Finset.sum_range_id]
    simp [dim, Nat.mul_comm, Nat.add_comm]
    rw [show 1 + (d+1) = d+2 by omega]

theorem sum_y (d : ℕ) : (∑ i : Idx d, i.val.2) = wt d := by
  let swap : Idx d ≃ Idx d :=
    ⟨fun i => ⟨i.val.swap, by simpa [Nat.add_comm] using i.property⟩,
     fun i => ⟨i.val.swap, by simpa [Nat.add_comm] using i.property⟩,
     fun _ => rfl, fun _ => rfl⟩
  exact (swap.sum_comp (fun i => i.val.1)).trans (sum_x d)

theorem odd_step (d : ℕ) : oddCount (d+1) = oddCount d + (d+2)/2 := by
  unfold oddCount
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k+k+1+1)^2 = 4*(k^2+2*k+1) by ring,
      show (k+k+1)^2 = 4*(k^2+k)+1 by ring]
    omega
  · rw [show (2*k+1+1+1)^2 = 4*(k^2+3*k+2)+1 by ring,
      show (2*k+1+1)^2 = 4*(k^2+2*k+1) by ring]
    omega

theorem sum_odd (d : ℕ) : (∑ i : Idx d, i.val.1 % 2) = oddCount d := by
  have count (n : ℕ) : (∑ i ∈ Finset.range n, i%2) = n/2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      omega
  rw [sum_by_degree d (fun i => i%2)]
  simp_rw [count]
  induction d with
  | zero => simp [oddCount]
  | succ d ih =>
    rw [Finset.sum_range_succ _ (d+1), ih, odd_step]

end ConvexGraph.Packing
