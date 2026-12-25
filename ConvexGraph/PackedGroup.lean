import ConvexGraph.SmallVolume
import ConvexGraph.Lemma41
import ConvexGraph.NoLine
import ConvexGraph.Cover
import ConvexGraph.Factor
import ConvexGraph.Groups

/-!
# From a group of lattice points to a packed factor

The input contains no polynomial. Use the small determinant to get an equation
for all points, pass to a primitive factor on a large subset, and apply Lemma 4.1.
-/

noncomputable section

open Matrix ConvexGraph.Adapted

namespace ConvexGraph.Packing

/-- Sufficient smallness for all maximal evaluation minors to vanish. -/
def Tube.Small (T : Tube) (b : ℝ) (D : ℕ) : Prop :=
  (Nat.factorial (dim D) : ℝ) * ((b^2+1)^D)^dim D *
      volumeFactor D (T.q*T.P) (T.h/T.P) < 1

/-- All conclusions needed from the factor, including the number of incidences. -/
def Tube.HasPackedFactor (T : Tube) (D j : ℕ) (η K N : ℝ) {ι : Type*} [Fintype ι]
    (X : ι → ℕ) (Y : ι → ℤ) : Prop :=
  ∃ e, 2 ≤ e ∧ e ≤ D ∧ ∃ (φ : Idx e → ℤ) (c : Idx e → ℝ),
    Primitive φ ∧ Irreducible (toPoly (fun i => (φ i : ℚ))) ∧
    (toPoly (fun i => (φ i : ℚ))).totalDegree = e ∧
    e*j < (Finset.univ.filter (fun i => mon e (X i : ℤ) (Y i) ⬝ᵥ φ = 0)).card ∧
    T.Expands φ c ∧ ‖c‖ ≤ K * (N ^ η * (T.q*T.P)^e)

theorem packed_group (D : ℕ) (hD : 2 ≤ D) {η b : ℝ} (hη : 0 < η) (hb : 1 ≤ b) :
  ∃ (j : ℕ) (K : ℝ), D < j ∧ 0 < K ∧
  ∀ (T : Tube) (N : ℝ) (f : ℝ → ℝ) {ι : Type*} [Fintype ι] (X : ι → ℕ) (Y : ι → ℤ),
    1 ≤ N → T.q*T.P ≤ 1 → T.h/T.P ≤ b*N → T.Small b D →
    StrictConvexOn ℝ unitSeg f → Function.Injective X →
    (∀ i, X i ∈ hits f N) → (∀ i, N * f ((X i : ℝ)/ N) = (Y i : ℝ)) →
    D*j < Fintype.card ι → (∀ i, T.Contains b (X i : ℤ) (Y i)) →
    T.HasPackedFactor D j η K N X Y := by
  obtain ⟨j,K,hj,hK,h⟩ := lemma_4_1 D hη hb
  refine ⟨j,K,hj,hK,?_⟩
  intro T N f ι inst X Y hN hu hv hs hf hx hh hy hM ht
  have hpos := volume_pos D (mul_pos T.q_pos T.P_pos) (div_pos T.h_pos T.P_pos)
  have hQ := frame_cover_rat T.frame D (show 1 ≤ b^2 + 1 by nlinarith)
    (fun i => (X i : ℤ)) Y (fun i => T.inTube hb (ht i)) hpos hs
  obtain ⟨e,he,φ,hp,hirr,hdeg,hm⟩ :=
    select_primitive_factor (fun i => (X i : ℤ)) Y j D hM hQ
  let S := Finset.univ.filter (fun i => mon e (X i : ℤ) (Y i) ⬝ᵥ φ = 0)
  have hs' : e*j < Fintype.card ↥S := by rw [Fintype.card_coe]; exact hm
  have hz (i : ↥S) : mon e (X i.val : ℤ) (Y i.val) ⬝ᵥ φ = 0 :=
    (Finset.mem_filter.mp i.property).2
  have hxs : Function.Injective (fun i : ↥S => X i.val) := hx.comp Subtype.val_injective
  have hxz : Function.Injective (fun i : ↥S => (X i.val : ℤ)) :=
    fun _ _ heq => hxs (Int.ofNat_injective heq)
  obtain ⟨⟨c,hc,_⟩,hbound⟩ := h j le_rfl e he T N φ (fun i : ↥S => (X i.val : ℤ))
    (fun i => Y i.val) hN hu hv hp hirr hdeg hxz hs' hz (fun i => ht i.val)
  refine ⟨e, ?_, he, φ, c, hp, hirr, hdeg, hm, hc, hbound c hc⟩
  have hdegpos := (degree_pos_of_nonunit hirr.ne_zero hirr.not_isUnit).trans_eq hdeg
  by_contra! hsmall
  have he1 : e = 1 := by omega
  subst e
  have hle := no_line_on_hits (zero_lt_one.trans_le hN) hf _ (fun i : ↥S => Y i.val) hxs
    (fun i => hh i.val) (fun i => hy i.val) φ hp hz
  rw [one_mul] at hs'
  omega

open ConvexGraph.Groups

/-- All integral points of an actual full group lie in this tube. -/
def Tube.ContainsGroup (T : Tube) (b : ℝ) {f : ℝ → ℝ} {N : ℝ} {L : ℕ}
    (i : Index (hits f N) L) : Prop :=
  ∀ k : Fin L, ∀ y : ℤ, N * f ((point (hits f N) L i k : ℝ) / N) = (y : ℝ) →
    T.Contains b (point (hits f N) L i k : ℤ) y

/-- §§2–4 combined. Any fixed power saving α in qP suffices. For example,
α = 4τ in §3, and α = 7τ/2 also works for the relaxed BV model.
The constants and the group length budget come before the curve and the group. -/
theorem packed_full_group {α η b : ℝ} (hα : 0 < α) (hη : 0 < η) (hb : 1 ≤ b) :
    ∃ (D j : ℕ) (K N₀ : ℝ), 2 ≤ D ∧ D < j ∧ 0 < K ∧ 1 ≤ N₀ ∧
    ∀ L > D * j, ∀ N ≥ N₀, ∀ f : ℝ → ℝ, StrictConvexOn ℝ unitSeg f →
    ∀ (i : Index (hits f N) L) (T : Tube),
    T.q * T.P ≤ b * N ^ (-α) → T.h / T.P ≤ b * N → T.ContainsGroup b i →
    ∃ Y : Fin L → ℤ, (∀ k, N * f ((point (hits f N) L i k : ℝ) / N) = (Y k : ℝ)) ∧
      T.HasPackedFactor D j η K N (point (hits f N) L i) Y := by
  obtain ⟨D,hD,N₀,hsmall⟩ :=
    small_volume_eventually (show 0 < α / 4 by positivity) hb
  obtain ⟨j,K,hj,hK,hpack⟩ := packed_group D hD hη hb
  refine ⟨D,j,K,max 1 N₀,hD,hj,hK,le_max_left _ _,?_⟩
  intro L hL N hN f hf i T hu hv ht
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hN
  obtain ⟨hu',hs⟩ := hsmall N hn' _ _ (mul_pos T.q_pos T.P_pos)
    (by rwa [show 4 * (α / 4) = α by ring]) (div_pos T.h_pos T.P_pos) hv
  have hex (k : Fin L) : ∃ y : ℤ, N * f ((point (hits f N) L i k : ℝ) / N) = (y : ℝ) :=
    ((mem_hits (zero_le_one.trans hn)).mp (point_mem i k)).2
  choose Y hy using hex
  refine ⟨Y,hy,hpack T N f _ Y hn hu' hv hs hf (point_strictMono i).injective
    (point_mem i) hy ?_ (fun k => ht k _ (hy k))⟩
  rwa [Fintype.card_fin]

end ConvexGraph.Packing
