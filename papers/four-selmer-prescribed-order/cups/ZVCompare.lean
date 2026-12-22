import ZVLine

/-! Tangent values on the source stabilizer. The mixed block uses only
one norm tangent. The internal blocks use two of them and the common
factor disappears. -/
noncomputable section
open TauCeti ContCohomology WeierstrassCurve CasselsRelations.Arith
namespace FourSelmer.Bridge
open Delta Mixed
variable {K : Type} [Field K] [CharZero K]
    {X : WeierstrassCurve K} [X.IsElliptic]
    {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)} {A : CharBit K}
    {T U V : X.TorsionCoeff 2} {e i j s u v w t a b c d : SeparableClosure K}
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K

def Compares (z : Lift x) (A : CharBit K) (n : U ≠ 0) (ℓ : L) : Prop :=
  ∃ f : Lift x, FromPoint f ∧
    ∀ g : G, A.bit g = 0 → Sees (K:=K) g ℓ (test n ((diff f z).val g))

variable (p : ∀ g : AbsoluteGaloisGroup K, x.val g = select T (A.bit g))
    (h : Face T e) (y : Face U i) (z : Face V j)
    (E : Roots (X⁄(SeparableClosure K)) e i j)
    (m : Controlled A s) (r : SamplePoint s (i-e) (j-e) u v w t)
    (N : NormDatum s (i-e) a b)
    (F : Lift x) (α : Reads F A y.nz (gamma s a b (i-e)))
    (q : tangent s (i-e) a b u v t ≠ 0)
include p h y z E m r N F α q
set_option maxHeartbeats 650000

theorem mixed_entry :
    Compares F A y.nz (-(v+w)*tangent s (i-e) a b u v t) := by
  obtain ⟨f,o,l,_⟩ := at_sample p h y z E m r
  refine ⟨f,o,fun g k => ?_⟩
  have k₁ := r.sep (fun a => E.ji (by linear_combination -a))
  exact r.line k₁ N (sub_ne_zero.mpr E.ie) m.nz q g ((m.fixed g).mpr k) _ (l.delta α g k)

theorem inner_entry (M : NormDatum s (j-e) c d)
    (β : Reads F A z.nz (gamma s c d (j-e))) (l : tangent s (j-e) c d u w t ≠ 0) :
    Compares F A h.nz (tangent s (i-e) a b u v t * tangent s (j-e) c d u w t) := by
  obtain ⟨f,o,f₁,f₂⟩ := at_sample p h y z E m r
  refine ⟨f,o,fun g k => ?_⟩
  have k₁ := r.sep (fun a => E.ji (by linear_combination -a))
  have k₂ : w+v ≠ 0 := by rw [add_comm];exact k₁
  have fs := (m.fixed g).mpr k
  have r₁ := r.line k₁ N (sub_ne_zero.mpr E.ie) m.nz q g fs _ (f₁.delta α g k)
  have r₂ := r.flip.line k₂ M (sub_ne_zero.mpr E.je) m.nz l g fs _ (f₂.delta β g k)
  rw [add_comm w v] at r₂
  rw [←test_third h.nz y.nz z.nz (h.ne y E.ie.symm) (h.ne z E.je.symm) (y.ne z E.ji.symm)]
  exact r₁.internal r₂ (by rw [map_neg,map_add,r.fv,r.fw]) (neg_ne_zero.mpr k₁)

#print axioms mixed_entry
#print axioms inner_entry
end FourSelmer.Bridge
