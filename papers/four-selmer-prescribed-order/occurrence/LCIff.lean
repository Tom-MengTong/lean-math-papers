import LCGlobal
import FNFinite

/-! The actual cohomological Selmer condition is equivalent to the
projective equations over the real field and every rational p-adic field. -/
open FourSelmer.Place.Cover
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {τ : QFinPlaces} {σ : QRealPlace}
    {d P M a b c : ℚ} [(Family.curve d P M).IsElliptic]

theorem Represents.soluble (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    {x : Two (Family.curve d P M) τ σ} (h : Represents x (2*d*P) (2*d*M) a b c) :
    Family.Everywhere (2*d*P) (2*d*M) a b c := by
  refine ⟨?_,fun p _ => h.local_all p hd hp hm hs⟩
  let W := (Family.curve d P M).toAffine
  let z := explicit₂ (Family.curve d P M) τ σ (Multiplicative.ofAdd x)
  have g := ((W.mem_selmerGroup₂_iff ℤ (fun _ : Unit => ℝ)).mp z.property).2.2 ()
  have eq (x : ℚ) : algebraMap ℚ ℝ x = (x:ℝ) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℝ) x
  simpa only [eq] using Family.local_sol ℝ hd hp hm hs _ h g

theorem triple_iff (τ : QFinPlaces) (σ : QRealPlace)
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0) :
    (∃ x : Two (Family.curve d P M) τ σ, Represents x (2*d*P) (2*d*M) a b c) ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ IsSquare (a*b*c) ∧ Family.Everywhere (2*d*P) (2*d*M) a b c := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨A,B,C,N⟩ := h.rational hd hp hm hs
    exact ⟨A,B,C,N,h.soluble hd hp hm hs⟩
  · rintro ⟨A,B,C,N,S⟩
    exact of_everywhere τ σ hd hp hm hs A B C N S

#print axioms triple_iff
end FourSelmer.Pick
