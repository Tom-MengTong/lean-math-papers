import TTFull
import FNGroup

/-! Exact count of the overlap-free translates in genuine two-Selmer.
Full coverage is equivalent to a cardinality upper bound. -/
open FourSelmer.Replace FourSelmer.NormGrid FourSelmer.Chart FourSelmer.Flip
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {ν : Bool} {l k : ℤ} {p d r : ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    [(model ν l k p d).IsElliptic]

def translate (x : markedSet τ σ ν l k p d × torsionPart (model ν l k p d) τ σ) :
    Two (model ν l k p d) τ σ :=
  x.1.val + x.2.val

variable (s : RowSize l k p d) (t : Pivotal ν l k p d r)
include s

lemma RowSize.two_order (ν : Bool) (τ : QFinPlaces) (σ : QRealPlace) :
    Nat.card (Two (model ν l k p d) τ σ) =
    2 ^ ((realRow (rational τ σ) ν l k p d).r+2) := by
  have a := (s.structured ν τ σ).1.2.1
  rw [realRow,dite_eq_left (s.nonsingular ν)] at a ⊢
  exact a

lemma RowSize.translates (ν : Bool) (τ : QFinPlaces) (σ : QRealPlace)
    [(model ν l k p d).IsElliptic] :
    Function.Injective (translate (τ:=τ) (σ:=σ) (ν:=ν) (l:=l) (k:=k) (p:=p) (d:=d)) := by
  obtain ⟨_,g⟩ := s.pivotal ν
  rintro ⟨x,b⟩ ⟨y,c⟩ e
  change x.val + b.val = y.val + c.val at e
  have eq : x.val - y.val = c.val - b.val := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)
  have h := (torsionPart _ τ σ).sub_mem c.property b.property
  have q := g.rigid s x.property y.property (eq.symm ▸ h)
  exact Prod.ext (Subtype.ext q) (Subtype.ext (add_left_cancel (e.trans (by rw [q]))))

include t in
theorem Pivotal.cover_iff :
    (∀ x : Two (model ν l k p d) τ σ, t.test s x = 0 → x ∈ markedSet τ σ ν l k p d) ↔
    Nat.card (Two (model ν l k p d) τ σ) ≤ 4 * Nat.card (markedSet τ σ ν l k p d) := by
  let f := translate (τ:=τ) (σ:=σ) (ν:=ν) (l:=l) (k:=k) (p:=p) (d:=d)
  have := s.finite_two ν τ σ
  have inj : Function.Injective f := s.translates ν τ σ
  have ht : Nat.card (markedSet τ σ ν l k p d × torsionPart (model ν l k p d) τ σ) =
      4 * Nat.card (markedSet τ σ ν l k p d) := by rw [Nat.card_prod,s.part,mul_comm]
  rw [← ht]
  constructor
  · intro u
    have hit : Function.Surjective f := by
      intro x
      obtain ⟨y,⟨hy,e⟩,_⟩ := t.normalize s x
      refine ⟨(⟨y,u y e⟩,⟨_,hy⟩),?_⟩
      exact add_sub_cancel _ _
    exact (Nat.card_eq_of_bijective f ⟨inj,hit⟩).symm.le
  intro le x hx
  obtain ⟨⟨v,w⟩,e⟩ := (inj.bijective_of_nat_card_le le).2 x
  change v.val+w.val = x at e
  have m : x-v.val ∈ torsionPart _ τ σ := by rw [←e,add_sub_cancel_left]; exact w.property
  have h := t.test_inj s m (hx.trans (t.normal s v.property).symm)
  exact h.symm ▸ v.property

#print axioms RowSize.translates
#print axioms Pivotal.cover_iff
end FourSelmer.Pick
