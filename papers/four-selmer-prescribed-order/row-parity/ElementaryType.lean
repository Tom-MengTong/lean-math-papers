import PrimaryTwo
import RadicalDegree

open FourSelmer.Flip
namespace FourSelmer.GroupType

theorem elementary_type {H : Type} [AddCommGroup H] (r : ℕ) :
    elementary H ∧ Nat.card (primary H) = 2^r ↔
    Nonempty (primary H ≃+ (Fin r → F)) := by
  constructor
  · rintro ⟨he,hc⟩
    have : Finite (primary H) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
    have hk (x : primary H) : (2:ℕ) • x = 0 := by
      obtain ⟨n,hn⟩ := x.property
      exact Subtype.ext (he n x.val hn)
    let _ := AddCommGroup.zmodModule (n:=2) hk
    rw [←degree hc]
    exact ⟨(Module.finBasis F (primary H)).equivFun.toAddEquiv⟩
  · rintro ⟨e⟩
    refine ⟨?_,by rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fin,Nat.card_zmod]⟩
    intro n x hx
    let y : primary H := ⟨x,n,hx⟩
    have hz : (2:ℕ) • y = 0 := by
      apply e.injective
      rw [map_nsmul,map_zero]
      funext i
      exact (show ∀ a : ZMod 2, (2:ℕ) • a = 0 by decide) (e y i)
    exact congrArg Subtype.val hz
#print axioms elementary_type
end FourSelmer.GroupType
