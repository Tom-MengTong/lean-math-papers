import ResidueGap
import WindowCost

open Real Filter Finset
noncomputable section
namespace FourSelmer.Signs

theorem remove_crt {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (ha : Allowed A) (hne : A.Nonempty) {κ B : ℝ}
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hb : 1 ≤ B)
    {l k : ℤ} (hl : l ≠ 0) (hz : k ≠ 0) (r : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let D := twists (2*h) (window A h)
      0 < D.card ∧ ∀ (P T : Finset ℕ) (a N : ℕ), P ⊆ range N →
      (N:ℝ) ≤ B*X → X ≤ B*log X*P.card → (T.card:ℝ) ≤ B*log X →
      ∀ (t : ℕ → ℕ), (∀ i ∈ P, t i ∈ T) →
      ∀ (α w : ℕ → ℂ) (u : ℕ → ℕ → ℕ → ℂ),
        (∀ i ∈ P, ‖α i‖ ≤ 1) → (∀ d ∈ D, ‖w d‖ ≤ 1) →
        (∀ j n z, ‖u j n z‖ ≤ 1) →
        ‖gap P D a h l k t α w u‖ / ((P.card:ℝ)*D.card) ≤ K / (log X)^r := by
  obtain ⟨K,hK,hA⟩ := Period.remove_residues ha hne hk hu hb r
  let C := Replace.logCost 20 (4/κ) ⌈r⌉₊
  have hc : 0 < C := by unfold C Replace.logCost; positivity
  refine ⟨K+C,by positivity,?_⟩
  filter_upwards [hA,(height_tends hk).eventually (large_factor l.natAbs),
    (height_tends hk).eventually (large_factor k.natAbs),
    (height_tends hk).eventually (eventually_ge_atTop (1:ℕ)),eventually_ge_atTop (exp 1)]
    with X hX hL hZ hh hx
  intro h D
  refine ⟨hX.1,?_⟩
  intro P T a N hp hn hs ht t hit α w u hα hw hf
  have hmean := hX.2 P T a N hp hn hs ht t hit α w (table l k u) hα hw
    (fun j _ d _ x => TestLaw.model_norm _ _ (hf j _))
  have hpos : 0 < cutoff h/2 := by unfold cutoff; positivity
  have hq (q : ℕ) (hmem : q ∈ window A h) :
      (l:ZMod q) ≠ 0 ∧ (k:ZMod q) ≠ 0 ∧ cutoff h/2 ≤ q := by
    have hq := ((mem_primePool _ _ _ q).mp hmem).2.1
    exact ⟨coefficient hl (hL.trans_lt hq),coefficient hz (hZ.trans_lt hq),hq.le⟩
  have he := split_gap (ha.pool h) hpos hq P a t α w u hα hw hf
  have cp : 0 < (P.card:ℝ) := by
    by_contra! ht'
    rw [le_antisymm ht' (Nat.cast_nonneg _),mul_zero] at hs
    exact ((exp_pos _).trans_le hx).not_ge hs
  have cd : 0 < (D.card:ℝ) := Nat.cast_pos.mpr hX.1
  have hd := mul_pos cp cd
  rw [add_div,add_comm]
  apply le_trans _ (add_le_add (crt_cost hk hu hx r hh) hmean)
  rw [div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne',mul_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left he _)
#print axioms remove_crt
end FourSelmer.Signs
