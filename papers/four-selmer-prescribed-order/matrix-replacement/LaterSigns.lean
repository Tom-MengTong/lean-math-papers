import FixedLater

/-! Pointwise stability of every later visible entry. The dimensions
and the actual sets of active positions need not be the same. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {n t U p h : ℕ} {m m' : List ℕ} {i j : Fin (n+1)}
  {d d' : Frame (n+1)} {v : Bits (Side (n+1))} {u : Bits (Fin (n+1))}
  {a : ReadingTable} {w : Side (n+1)}

lemma Shift.left (c : Shift t U m m' i) (hi : i < j) (hv : after j u) :
    wPrimes t U m u = wPrimes t U m' u := by
  rw [wPrimes,wPrimes,←c.pivots]
  refine c.same ?_ (later_avoid _ hi hv)
  intro x hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (atIndex_lt k)

lemma Shift.right (c : Shift t U m m' i) (hi : i < j)
    (ad : Aligned t p U m d) (ad' : Aligned t p U m' d')
    (hv : OnSide d.right j u) (hv' : OnSide d'.right j u) (hne : u ≠ 0) :
    yPrimes t U m u = yPrimes t U m' u ∧ extras t U m j = extras t U m' j := by
  have hj := ad.Ycurrent hv hne
  have hj' := ad'.Ycurrent hv' hne
  have hs' := ad'.Yset hv'
  rw [←c.pivots] at hj' hs'
  have hn : atIndex (n+1) (piv t U m) i ∉ piv t U m :=
    fun he => (mem_sdiff.mp hj).2 (later he hi.le)
  have hy := c.borrowed hn (ad.Yset hv) hs' (later_avoid _ hi (later_known hv))
  have hz := c.borrowed hn (singleton_subset_iff.mpr hj) (singleton_subset_iff.mpr hj')
    (fun h => hi.ne (atIndex_inj _ _ (mem_singleton.mp h)))
  constructor
  · rw [yPrimes,yPrimes,←c.pivots,completed,completed,primes,primes,image_union,image_union]
    have hx := c.left hi (later_known hv)
    rw [wPrimes,wPrimes,←c.pivots] at hx
    exact congrArg₂ (· ∪ ·) hx hy.2
  · rw [extras,extras,←c.pivots]
    exact hz.2

theorem Shift.later (c : Shift t U m m' i) (hi : i < j)
    (ad : Aligned t p U m d) (ad' : Aligned t p U m' d')
    (H : Internal a h t p U m d) (H' : Internal a h t p U m' d')
    (hv : live d j v) (hv' : live d' j v) :
    Sources.leftSign d j v = Sources.leftSign d' j v ∧
      Sources.rightSign d j v = Sources.rightSign d' j v := by
  obtain ⟨wl,yr⟩ := split_live hv
  obtain ⟨wl',yr'⟩ := split_live hv'
  constructor
  · by_cases hn : L v = 0
    · rw [left_empty hn,left_empty hn]
    rw [Sources.leftSign,Sources.leftSign,H.W _ _ wl hn,H'.W _ _ wl' hn,
      c.point_eq hi,c.left hi (later_known wl)]
  · by_cases hn : R v = 0
    · rw [right_empty hn,right_empty hn]
    obtain ⟨hy,ht⟩ := c.right hi ad ad' yr yr' hn
    rw [Sources.rightSign,Sources.rightSign,H.Y _ _ yr hn,H'.Y _ _ yr' hn,
      c.point_eq hi,ht,hy]

theorem Shift.stable (c : Shift t U m m' i) (hi : i < j)
    (ad : Aligned t p U m d) (ad' : Aligned t p U m' d')
    (H : Internal a h t p U m d) (H' : Internal a h t p U m' d')
    (hv : active d j w) (hv' : active d' j w) : d.data j w = d'.data j w := by
  obtain ⟨hx,hy⟩ := c.later hi ad ad' H H' (live_one hv) (live_one hv')
  apply sgn_inj
  rw [single_phase hv,single_phase hv',hx,hy]

#print axioms Shift.right
#print axioms Shift.stable
end
end FourSelmer.Pick
