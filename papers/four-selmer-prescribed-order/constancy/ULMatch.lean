import ULBack

/-! A single actual observation pins down the bit as soon as
the local tangent rule is available. -/
open FourSelmer.Replace FourSelmer.Place FourSelmer.Place.Cover FourSelmer.NormGrid
namespace FourSelmer.Pick
variable {A q : ℕ} {U V : ℚ} {x y : Bit}

lemma TestedW.eq (r : PairRule A q (U+V) U (sgn y)) (e : TestedW A q U V x) : x = y := by
  obtain ⟨⟨a,ha⟩,⟨c,hc⟩,o⟩ := e
  obtain ⟨f,h,hn,loc,eq⟩ := o a c ha hc
  exact sgn_inj (eq.trans ((r a c ha hc).rule f h hn (fun p _ => back_W ha hc (loc p))).symm)

lemma TestedY.eq (r : PairRule A q (-(U+V)) (-V) (sgn y)) (e : TestedY A q U V x) :
    x = y := by
  obtain ⟨⟨a,ha⟩,⟨c,hc⟩,o⟩ := e
  obtain ⟨f,h,hn,loc,eq⟩ := o a c ha hc
  exact sgn_inj (eq.trans ((r a c ha hc).rule f h hn (fun p _ => back_Y ha hc (loc p))).symm)

lemma TestedWY.eq
    (r : ∀ a : Point A, a.N = U+V → MixedTangents a V q (sgn y))
    (e : TestedWY A q U V x) : x = y := by
  obtain ⟨a,hA,ha,f,h,hn,loc,eq⟩ := e
  exact sgn_inj (eq.trans ((r a ha).rule f h hn (fun p _ => back_mixed hA ha (loc p))).symm)

#print axioms TestedW.eq
#print axioms TestedY.eq
#print axioms TestedWY.eq
end FourSelmer.Pick
