module

public import CasselsArithmetic.SmallPlaceFinite
public import CasselsArithmetic.FixedTwistBlocks

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace SmallPlace
open Primes CasselsRelations.Frame FixedTwist
variable {I J C : Type} [Fintype I] [Fintype J] [AddCommGroup C]

/-- Alternating forms agree once they agree with the first input in
the kernel of one binary character. No basis of that kernel is needed. -/
theorem codim_one (b : C →+ F) (S R : C → C → F)
    (add : ∀ x y z, S (x+y) z = S x z + S y z)
    (symm : ∀ x y, S x y = S y x) (alt : ∀ x, S x x = 0)
    (add' : ∀ x y z, R (x+y) z = R x z + R y z)
    (symm' : ∀ x y, R x y = R y x) (alt' : ∀ x, R x x = 0)
    (eq : ∀ x y, b x = 0 → S x y = R x y) (x y : C) : S x y = R x y := by
  rcases binary (b x) with e|e
  · exact eq _ _ e
  rcases binary (b y) with f|f
  · rw [symm,symm']
    exact eq _ _ f
  have d := eq (x+y) y (by rw [map_add,e,f];decide)
  rwa [add,alt,add_zero,add',alt',add_zero] at d

def modelForm (v : I → J → F) (a : I → F) (x y : J → F) : F :=
  ∑ i, a i * pair (v i) (v i) x y

theorem model_add (v : I → J → F) (a : I → F) (x y z : J → F) :
    modelForm v a (x+y) z = modelForm v a x z + modelForm v a y z := by
  simp only [modelForm,pair,add_mul,dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  abel

theorem model_symm (v : I → J → F) (a : I → F) (x y : J → F) :
    modelForm v a x y = modelForm v a y x := by
  simp only [modelForm,pair,mul_comm x y]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (dot (v i) x)]

theorem model_alt (v : I → J → F) (a : I → F) (x : J → F) :
    modelForm v a x x = 0 := by simp [modelForm,self]

def signMap (s : J → F) (p : C →+ (J → F)) : C →+ F :=
  AddMonoidHom.mk' (fun x => dot s (p x)) (by
    intro x y
    simp only [map_add,dot,Pi.add_apply,mul_add,Finset.sum_add_distrib])

theorem from_zero_sign (s : J → F) (p : C →+ (J → F)) (v : I → J → F)
    (a : I → F) (c : F) (S : C → C → F)
    (add : ∀ x y z, S (x+y) z = S x z + S y z)
    (symm : ∀ x y, S x y = S y x) (alt : ∀ x, S x x = 0)
    (silent : ∀ x y, pair s s (p x) (p y) = 0)
    (raw : ∀ x y, dot s (p x) = 0 → S x y = localSum v a s c (p x) (p y))
    (x y : C) : S x y = modelForm v a (p x) (p y) := by
  refine codim_one (signMap s p) S (fun u w => modelForm v a (p u) (p w))
    add symm alt (fun u w z => by rw [map_add,model_add])
    (fun _ _ => model_symm ..) (fun _ => model_alt ..) ?_ x y
  intro i j e
  change dot s (p i) = 0 at e
  have u := silent i j
  rw [pair,e,zero_mul,add_zero] at u
  rw [raw i j e,separate,u,mul_zero,zero_add]
  rfl

end SmallPlace
end
end CasselsRelations.Arith
