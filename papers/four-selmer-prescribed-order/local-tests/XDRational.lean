import XDReal
import XDDeep
import XDGap
import XDTriple
import LCIff

/-! Extract these local tests simultaneously from an actual cohomological
Selmer class. No cardinality theorem for local points is needed. -/
open FourSelmer.Place.Cover
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Local

structure EveryTriple (U V a b c : ℚ) : Prop where
  hu : U ≠ 0
  hv : V ≠ 0
  hw : U+V ≠ 0
  ha : a ≠ 0
  hb : b ≠ 0
  hc : c ≠ 0
  norm : IsSquare (a*b*c)
  localPts : Family.Everywhere U V a b c

namespace EveryTriple
variable {U V a b c : ℚ} (t : EveryTriple U V a b c)
include t

lemma at_real : Feasible (U:ℝ) V a b c := by
  obtain ⟨s⟩ := t.localPts.1
  exact feasible_of_sol (Rat.cast_ne_zero.mpr t.ha) (Rat.cast_ne_zero.mpr t.hb)
    (Rat.cast_ne_zero.mpr t.hc) (by obtain ⟨x,hx⟩ := t.norm; exact ⟨x,by exact_mod_cast hx⟩) s

lemma at_prime (p : ℕ) [Fact p.Prime] : Feasible (U:ℚ_[p]) V a b c := by
  obtain ⟨s⟩ := t.localPts.2 p
  exact feasible_of_sol (Rat.cast_ne_zero.mpr t.ha) (Rat.cast_ne_zero.mpr t.hb)
    (Rat.cast_ne_zero.mpr t.hc) (by obtain ⟨x,hx⟩ := t.norm; exact ⟨x,by exact_mod_cast hx⟩) s

lemma support_at (p : ℕ) [Fact p.Prime] :
    (padicValRat p U = 0 → padicValRat p V = 0 → padicValRat p a % 2 = 0) ∧
    (padicValRat p U = 0 → padicValRat p (U+V) = 0 → padicValRat p b % 2 = 0) ∧
    (padicValRat p V = 0 → padicValRat p (U+V) = 0 → padicValRat p c % 2 = 0) :=
  (t.localPts.2 p).elim (parity t.ha t.hb t.hc t.norm t.hu t.hv t.hw p)

lemma total_at (p : ℕ) [Fact p.Prime] :
    (padicValRat p a + padicValRat p b + padicValRat p c) % 2 = 0 := by
  simpa only [Padic.valuation_ratCast] using (t.at_prime p).total

end EveryTriple
end FourSelmer.Local

namespace FourSelmer.Pick
variable {τ : QFinPlaces} {σ : QRealPlace} {d P M a b c : ℚ}
    [(Family.curve d P M).IsElliptic] {x : Two (Family.curve d P M) τ σ}

theorem Represents.everyTriple (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (h : Represents x (2*d*P) (2*d*M) a b c) : Local.EveryTriple (2*d*P) (2*d*M) a b c := by
  obtain ⟨ha,hb,hc,hn⟩ := h.rational hd hp hm hs
  have e := Family.separated hd hp hm hs
  exact ⟨e.first,e.second,e.both,ha,hb,hc,hn,h.soluble hd hp hm hs⟩

#print axioms Represents.everyTriple
#print axioms Local.EveryTriple.at_prime
#print axioms Local.EveryTriple.at_real
end FourSelmer.Pick
