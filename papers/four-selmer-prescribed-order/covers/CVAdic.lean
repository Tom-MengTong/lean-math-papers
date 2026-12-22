import CVBase
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.SelmerGroup
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! Convert the finite completion in the étale Selmer condition to the
same p-adic field that is used for local symbols. This includes p = 2. -/
open FourSelmer.Place.Cover
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
local instance (p : ℕ) [Fact p.Prime] : Algebra ℚ ℚ_[p] := DivisionRing.toRatAlgebra
namespace FourSelmer.Family
variable {d P M a b c : ℚ}

lemma adic_sol (p : ℕ) [hp' : Fact p.Prime]
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra ℚ (L i)] :
    letI := elliptic hd hp hm hs
    let W := (curve d P M).toAffine
    ∀ z : W.selmerGroup₂ ℤ L, Writes W (2*d*P) (2*d*M) a b c z →
      Nonempty (Sol (↑(2*d*P):ℚ_[p]) ↑(2*d*M) a b c) := by
  intro W z h
  let _ : W.IsElliptic := elliptic hd hp hm hs
  let r : Nat.Primes := ⟨p,hp'.out⟩
  let v := (Rat.HeightOneSpectrum.primesEquiv (R:=ℤ)).symm r
  let e : v.adicCompletion ℚ →+* ℚ_[p] :=
    (Padic.adicCompletionEquiv ℤ r).symm.toAlgEquiv.toRingEquiv.toRingHom
  have hz := ((W.mem_selmerGroup₂_iff ℤ L).mp z.property).2.1 v
  let _ : CharZero (v.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
  obtain ⟨s⟩ := local_sol (v.adicCompletion ℚ) hd hp hm hs _ h hz
  have eq (x : ℚ) : e (algebraMap ℚ (v.adicCompletion ℚ) x) = (x:ℚ_[p]) := by
    simpa only [RingHom.comp_apply,Rat.cast_id] using
      map_ratCast (e.comp (algebraMap ℚ (v.adicCompletion ℚ))) x
  simpa only [eq] using (show Nonempty _ from ⟨s.map e⟩)

#print axioms adic_sol
end FourSelmer.Family
