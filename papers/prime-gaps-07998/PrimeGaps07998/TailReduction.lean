import PrimeGaps07998.ThinPrefix

/-! The entire logarithmic floor discrepancy and every product Bv in
the shorter prefix are paid uniformly, in both available orientations. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Filter Real

def stripC := 500 * SmallDiv.C tax * Fejer.boundConstant
def stripPrice (L : ℝ) := stripC * L^5 * exp (0.99999981 * L)

variable {L t y z : ℝ} {K : Finset ℕ} {ν : Column}

theorem strip_bound (ht : Tag L t K) (h : Regime L y z (exp (t*L)))
    (hv : Atom L ν ∨ ν = unitCol) :
    |errSum L t y z K ν - tailSum L t y z K ν| ≤ stripPrice L := by
  rw [strip_exact h]
  have hl := h.pos
  have hc := column_pos L
  have h₁ := short_bound h.ends (by positivity) (by norm_num : (0:ℝ) ≤ 2)
    (left_small h hv) (fun q _ => lam_limit h.large ht q)
  have h₂ := short_bound h.ends hc.le (by positivity)
    (fun _ hn => atom_small h.large hv hn) (right_small h.large ht)
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  have he : exp (tax*L)*exp ((1-2*slack)*L) = exp (0.99999981 * L) := by
    rw [← exp_add]
    unfold tax slack
    ring_nf
  rw [stripPrice,← he]
  unfold stripC columnLimit Fejer.rectanglePrice Fejer.uniform
  ring

theorem strip_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, stripPrice L ≤ ε * exp L := by
  simpa only [stripPrice,one_mul] using
    power_absorb 5 (by norm_num : (0.99999981:ℝ) < 1) he stripC

theorem tail_error (ht : Tag L t K) (h : Regime L y z (exp (t*L)))
    (hv : Atom L ν ∨ ν = unitCol) :
    |form (cutoff L β) (interval y z) (pref L t K) ν - tailSum L t y z K ν| ≤
      deltaCost L + floorCost L + stripPrice L := by
  exact (abs_sub_le _ (errSum L t y z K ν) _).trans
    (add_le_add (finite_error ht h hv) (strip_bound ht h hv))

def TailFloors : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
    ∀ y z t : ℝ, Regime L y z (exp (t*L)) →
    ∀ (K : Finset ℕ) (ν : Column), Tag L t K → (Atom L ν ∨ ν = unitCol) →
      |tailSum L t y z K ν| ≤ ε * exp L

theorem floors_of_tail (hs : TailFloors) : SignedFloors := by
  intro ε he
  filter_upwards [hs _ (half_pos he),strip_small (half_pos he),regime_eventually]
    with L h hstrip hr
  intro y z hy ho hz hw f g hf hg
  obtain ⟨t,K,ht,hf⟩ := hf
  have hR := hr y z t hy ho hz hw ht.bounds.1 ht.bounds.2
  refine Or.inl ⟨t,K,ht,hf,?_⟩
  have htail := h y z t hR K g ht hg
  have hmain := strip_bound ht hR hg
  refine (le_trans ?_ ((add_le_add hmain htail).trans ?_))
  · simpa only [sub_add_cancel] using abs_add_le
      (errSum L t y z K g - tailSum L t y z K g) (tailSum L t y z K g)
  · linarith only [hstrip]

theorem tail_of_short (hs : ShortPairs) : TailFloors := by
  intro ε he
  have hq := half_pos (half_pos he)
  filter_upwards [tendsto_exp_atTop.eventually (hs _ (half_pos he)),small_cost hq,strip_small hq]
    with L h hcost hstrip
  rw [log_exp] at h
  intro y z t hR K ν ht hv
  have hf := h y z hR.low hR.ord hR.high hR.width _ ν (atom_pref ht) hv
  have he' := tail_error ht hR hv
  have hd := abs_sub _ _ |>.trans (add_le_add hf he')
  rw [sub_sub_cancel] at hd
  exact hd.trans (by linarith only [hcost,hstrip])

theorem tail_iff_short : TailFloors ↔ ShortPairs :=
  ⟨fun h => short_of_floors (floors_of_tail h),tail_of_short⟩

end PrimeGaps.Sharp
