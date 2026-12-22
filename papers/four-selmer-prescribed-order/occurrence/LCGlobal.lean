import LCBase
import FNNorm

/-! A direct criterion for the existence of the stipulated rational
Selmer class. We use all completions, not a list of candidate places. -/
open FourSelmer.Place.Cover
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
local instance (p : ℕ) [Fact p.Prime] : Algebra ℚ ℚ_[p] := DivisionRing.toRatAlgebra
namespace FourSelmer.Family
variable {d P M a b c : ℚ}

def Everywhere (U V a b c : ℚ) : Prop :=
  Nonempty (Sol (U:ℝ) V a b c) ∧
  ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Sol (U:ℚ_[p]) V a b c)

lemma global (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : IsSquare (a*b*c))
    (s : Everywhere (2*d*P) (2*d*M) a b c) :
    letI := elliptic hd hp hm hs
    let W := (curve d P M).toAffine
    ∃ z : W.selmerGroup₂ ℤ (fun _ : Unit => ℝ), Writes W (2*d*P) (2*d*M) a b c z := by
  intro W
  let _ : W.IsElliptic := elliptic hd hp hm hs
  have e := separated hd hp hm hs
  have eq {L : Type} [Field L] [CharZero L] [Algebra ℚ L] (x : ℚ) : algebraMap ℚ L x = (x:L) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ L) x
  obtain ⟨z,hz⟩ := e.make ha hb hc
  refine ⟨⟨z,?_⟩,hz⟩
  apply (W.mem_selmerGroup₂_iff ℤ (fun _ : Unit => ℝ)).mpr
  refine ⟨(hz.norm e).1.mpr h,?_,?_⟩
  · intro v
    obtain ⟨r,rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R:=ℤ)).symm.surjective v
    let v := (Rat.HeightOneSpectrum.primesEquiv (R:=ℤ)).symm r
    let _ : CharZero (v.adicCompletion ℚ) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
    let _ : Fact r.val.Prime := ⟨r.property⟩
    obtain ⟨t⟩ := s.2 r.val
    let j : ℚ_[r.val] →+* v.adicCompletion ℚ :=
      (Padic.adicCompletionEquiv ℤ r).toAlgEquiv.toRingEquiv.toRingHom
    apply of_local_sol (v.adicCompletion ℚ) hd hp hm hs ha hb hc h _ hz
    simpa only [map_ratCast,eq] using (show Nonempty _ from ⟨t.map j⟩)
  · intro
    apply of_local_sol ℝ hd hp hm hs ha hb hc h _ hz
    simpa only [eq] using s.1
#print axioms global
end FourSelmer.Family

namespace FourSelmer.Pick
variable {d P M a b c : ℚ}
theorem of_everywhere (τ : QFinPlaces) (σ : QRealPlace)
    [(Family.curve d P M).IsElliptic] (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : IsSquare (a*b*c))
    (s : Family.Everywhere (2*d*P) (2*d*M) a b c) :
    ∃ x : Two (Family.curve d P M) τ σ, Represents x (2*d*P) (2*d*M) a b c := by
  obtain ⟨z,hz⟩ := Family.global hd hp hm hs ha hb hc h s
  obtain ⟨x,hx⟩ := (explicit₂ _ τ σ).surjective z
  subst z
  exact ⟨Multiplicative.toAdd x,hz⟩
#print axioms of_everywhere
end FourSelmer.Pick
