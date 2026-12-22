import XDClose
import TTLower

/-! Return from the new local tests to the actual Selmer classes. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {n p h r L K : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} [(model ν l k p (twist m)).IsElliptic]
  (z : Scope P Q l k h) (hm : m ∈ tuples (n+1) Q)
  (s : RowSize l k p (twist m)) (R : LinkedRow l k p m)
  (w : Pivotal ν l k p (twist m) r)
  {x : Two (model ν l k p (twist m)) τ σ} {a b c : ℚ}

lemma norm_bits
    (e : Represents x (Urow ν l p m) (Vrow ν l k p m) a b c) (hx : w.test s x = 0) :
    padicValRat p a % 2 = 0 ∧ padicValRat r a % 2 = 0 := by
  let _ : Fact p.Prime := ⟨s.prime⟩
  let _ : Fact r.Prime := ⟨w.prime⟩
  change (vbit p x,vbit r x) = (0,0) at hx
  rw [e.vbit_eq,e.vbit_eq,Prod.mk.injEq] at hx
  exact ⟨Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx.1),
    Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx.2)⟩

include z hm s R

lemma mark_of_label (e : Represents x (Urow ν l p m) (Vrow ν l k p m) a b c)
    (H : Local.LabelCertificate p (affineValue l k p) (twist m) a b c) :
    x ∈ markedSet τ σ ν l k p (twist m) := by
  let I := Local.cut (twist m) c
  let J := Local.cut (twist m) b
  have f := primeFactors_twist z.pool.basic hm
  obtain ⟨h₁,e₁⟩ := positions_pos f H.allowed.1
  obtain ⟨h₂,e₂⟩ := positions_pos f H.allowed.2.1
  have y := label_sum (pairwise_distinct z.pool.basic hm) h₂
  rw [e₂,H.allowed.2.2] at y
  have u : admissibleSets p (affineValue l k p) m (positionsOf m I,positionsOf m J) :=
    ⟨h₁,h₂,y.symm⟩
  obtain ⟨v,hv⟩ := (R _ u).realize τ σ ν z.pool hm s
  dsimp only [ProductClass,labelOf] at hv
  unfold I J at hv
  rw [e₁,e₂] at hv
  obtain ⟨hd,hp,hr⟩ := s.shifts ν
  obtain ⟨_,i⟩ := H.squareA
  obtain ⟨_,j⟩ := H.squareB
  obtain ⟨_,k'⟩ := H.squareC
  have he := e.compare hv (Family.separated hd hp hr (s.sum ν)) i j k'
  exact he.symm ▸ (show v ∈ markedSet τ σ ν l k p (twist m) from ⟨(I,J),H.allowed,hv⟩)

#print axioms norm_bits
#print axioms mark_of_label
end FourSelmer.Pick
