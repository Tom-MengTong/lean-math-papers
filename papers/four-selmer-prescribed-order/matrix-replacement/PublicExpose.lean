import PublicCoeff

/-! Keep the displayed data when passing from local readings to charts. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
noncomputable section
open scoped Classical
namespace FourSelmer.Chart.Observe
open Real Filter FourSelmer.Sample
variable {n h j : ℕ} {l k : ℤ} {both : Prop}
theorem expose (z : Stage n h) {a : ReadingTable} (hn : n+1 = 2*h) (d : Scope z.P z.Q l k h)
    (hr : z.r ∈ tuples n z.Q) (H : z.Reads both a l k) :
    ∃ a : ChartFormula both z.P z.Q z.G z.D z.t z.i z.v z.C z.y z.r l k,
      Seen z.Q z.G z.D z.t l k z.i z.v z.C z.y z.r a.s.trace := by
  obtain ⟨pub,st,e,R⟩ := H
  let j := z.C.pos z.y
  let lab := z.label l k d.pool hr
  let row := e.row a d hr z.y j z.support lab
  have ht : ∀ p ∈ z.support, z.t p = z.y.1.val+1 :=
    z.project fun q hq p hp hu => (R q hq p hp hu).width
  refine ⟨⟨e.gate a d j,row,z.sub,fun _ hq _ hp hu => z.cover hq hp hu,?_,?_,?_⟩,?_⟩
  · intro q hq p hp hu
    have hv := R q hq p (z.sub hp) hu
    have he : (affineValue l k p:ℤ) = l*p+k := Int.toNat_of_nonneg (d.positive p (z.sub hp)).le
    let _ : Fact q.Prime := ⟨(d.pool.basic q hq).1⟩
    exact ⟨⟨hu.1,(Gate.good_cast he).mpr hv.cop⟩,hv.W,
      hv.Y.trans (e.Y_eq a d hr z.y j z.support lab hu.1).symm⟩
  · intro q hq p hp p' hp' h1 h2 h3 hu
    exact z.determine d.pool hr ht pub st hq hp hp' h1 h2 h3 hu
  · intro hs
    have hq : ∀ p ∈ z.support, e.Qualified (z.y.1.val+1) l k p :=
      z.project fun q hq p hp hu => (R q hq p hp hu).source
    obtain ⟨p,hp⟩ := hs
    obtain ⟨hp',q,h,hu⟩ := mem_filter.mp (show p ∈ z.support from hp)
    have hv := R q h p hp' hu
    exact ⟨e.listed a d hr z.y j lab z.sub hq (label_count d.pool hn hr _ lab),
      e.computed a d hr z.y j lab hn z.sub hq hv.nz hv.jointly⟩
  · refine ⟨d.pool,?_⟩
    intro q hq p hp p' hp' he hu
    have hl : lab p = lab p' := congrArg Prod.fst he
    have hm : p%q = p'%q := congrArg (fun x => x.2.1) he
    have hc : bitsAt (z.y.1.val+1) (affineValue l k p) q =
        bitsAt (z.y.1.val+1) (affineValue l k p') q := congrArg (fun x => x.2.2) he
    rw [ht p hp]
    exact (same_of_label (j:=z.C.pos z.y) (H:=d.pool) (hr:=hr) (saved:=z.save)
      (y:=z.y) hl hm hc).1


#print axioms expose
end FourSelmer.Chart.Observe
