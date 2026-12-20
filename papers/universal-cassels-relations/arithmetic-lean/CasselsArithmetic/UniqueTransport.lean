module

public import CasselsArithmetic.DescendPair

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
variable {A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]

theorem match_readings (p : A →+ M) (q : B →+ M)
    (hp : Function.Injective p) (hq : Function.Injective q) (e : p.range = q.range) :
    ∃! f : A ≃+ B, ∀ x, p x = q (f x) := by
  have ex (x : A) : ∃ y, q y = p x := by
    change p x ∈ q.range
    rw [← e]
    exact ⟨x,rfl⟩
  choose g hg using ex
  let f := AddMonoidHom.mk' g (fun x y => hq (by rw [hg,map_add,map_add,hg,hg]))
  have h (x : A) : q (f x) = p x := hg x
  have i : Function.Injective f := fun x y m => hp (by rw [← h,← h y,m])
  have s : Function.Surjective f := by
    intro y
    have r : q y ∈ p.range := by rw [e]; exact ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := r
    exact ⟨x,hq ((h x).trans hx)⟩
  refine ⟨AddEquiv.ofBijective f ⟨i,s⟩,fun x => (h x).symm,fun l hl => ?_⟩
  exact AddEquiv.ext fun x => hq ((hl x).symm.trans (h x).symm)

theorem match_quotients (p : M →+ A) (q : M →+ B)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (e : ∀ x, p x = 0 ↔ q x = 0) :
    ∃! f : A ≃+ B, ∀ x, f (p x) = q x := by
  have k : p.ker ≤ q.ker := fun x hx => (e x).mp hx
  let f := p.liftOfSurjective hp ⟨q,k⟩
  have h (x : M) : f (p x) = q x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨q,k⟩ x
  have i : Function.Injective f := by
    intro a b t
    obtain ⟨x,rfl⟩ := hp a
    obtain ⟨y,rfl⟩ := hp b
    rw [h,h] at t
    rw [← sub_eq_zero,← map_sub,e,map_sub,t,sub_self]
  have s : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨p x,h x⟩
  refine ⟨AddEquiv.ofBijective f ⟨i,s⟩,h,fun l hl => ?_⟩
  apply AddEquiv.ext
  intro a
  obtain ⟨x,rfl⟩ := hp a
  exact (hl x).trans (h x).symm

end Plane
end
end CasselsRelations.Arith
