module

public import CasselsArithmetic.PlaneEvaluation

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

variable {S : Finset ℕ} {x y : ℤ}

def term (S : Finset ℕ) (x y : ℤ) (p : Nat.Primes) : F :=
  if p.val ∈ S then reading p.val x * reading p.val y else 0

theorem sum_delta {C C' : MS.LocalBr} {a b : F}
    (pr : ∀ p ∈ S, Nat.Prime p)
    (j : MS.Total C (ZMod.toRatAddCircle 2 a)) (k : MS.Total C' (ZMod.toRatAddCircle 2 b))
    (e : ∀ p : Nat.Primes, MS.finiteInv C' p - MS.finiteInv C p =
      ZMod.toRatAddCircle 2 (term S x y p)) :
    a + change S x y = b := by
  let f : {p // p ∈ S} → Nat.Primes := fun p => ⟨p.val,pr _ p.property⟩
  let T := S.attach.image f
  have mem (p : Nat.Primes) : p ∈ T ↔ p.val ∈ S := by
    constructor
    · intro m
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp m
      exact z.property
    intro m
    exact Finset.mem_image.mpr ⟨⟨_,m⟩,Finset.mem_attach _ _,rfl⟩
  have q : b - a = change S x y := by
    apply ZMod.toRatAddCircle_injective 2
    rw [map_sub,← k.sum,← j.sum,← finsum_sub_distrib k.support j.support]
    simp_rw [e]
    rw [finsum_eq_sum_of_support_subset _ (s := T) (by
      intro p hp
      apply (mem p).mpr
      by_contra m
      exact hp (by simp [term,m]))]
    unfold T
    rw [Finset.sum_image (by
      intro i _ l _ eq
      exact Subtype.ext (congrArg (fun a : Nat.Primes => a.val) eq)),change,map_sum,
      ← Finset.sum_attach S (fun p => ZMod.toRatAddCircle 2 (reading p x * reading p y))]
    exact Finset.sum_congr rfl fun p _ => by simp [f,term,p.property]
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp q).symm

end Twist
end
end CasselsRelations.Arith
