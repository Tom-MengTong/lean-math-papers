import XDMark

/-! Exact localized obligation for (L), shared by both applications.
It has no column, Selmer, pairing or averaging data in its statement. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Local
def OldCondition (p D L K : ℕ) (U V : ℚ) :=
  ∀ a b c : ℚ, EveryTriple U V a b c →
    On (2*L) (strip D a) → On (2*K) (strip D c) →
    (∀ [Fact p.Prime], IsSquare ((strip D c):ℚ_[p])) → OldTests D a c
end FourSelmer.Local

namespace FourSelmer.Pick
variable {n p h L K : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} [(model ν l k p (twist m)).IsElliptic]
  (z : Scope P Q l k h) (hm : m ∈ tuples (n+1) Q)
  (s : RowSize l k p (twist m)) (R : LinkedRow l k p m)
include z hm s R

theorem localL_of_old
    (g : Local.SplitRow p (affineValue l k p) (twist m) L K (Urow ν l p m) (Vrow ν l k p m))
    (sp : Spans (affineValue l k p) m)
    (old : Local.OldCondition p (twist m) L K (Urow ν l p m) (Vrow ν l k p m)) :
    LocalL τ σ ν l k p m := by
  obtain ⟨r,w⟩ := s.pivotal ν
  have hr := Nat.mem_primeFactors.mpr ⟨w.prime,w.divides,s.free.ne_zero⟩
  apply (localL_iff z hm s R w).mpr
  intro x hx
  obtain ⟨a,b,c,ha⟩ := triple_for x
  obtain ⟨hd,hp,hn⟩ := s.shifts ν
  have t := ha.everyTriple hd hp hn (s.sum ν)
  obtain ⟨i,j⟩ := norm_bits s w ha hx
  have ef := primeFactors_twist z.pool.basic hm
  obtain ⟨sa,sc,_⟩ := g.normalized t i ef sp hr j
  have htest := old a b c t sa sc (fun [_] => g.third_p t i)
  exact mark_of_label z hm s R ha (g.label t i ef sp hr j htest)

#print axioms localL_of_old
end FourSelmer.Pick
