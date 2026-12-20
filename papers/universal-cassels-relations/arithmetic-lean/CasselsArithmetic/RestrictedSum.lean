module

public import CasselsArithmetic.TupleQuotient
import Mathlib.Algebra.FiniteSupport.Basic

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

open Function
variable {A B C S I : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup S]
    (D : C →+ B) (r : A →+ ErrorGroup D) (T : B →+ I → (S →+ ZMod 2))

/-- Sum a family of local functionals. Every use below requires finite support. -/
def totalTest (T : B →+ I → (S →+ ZMod 2)) (a : B) := ∑ᶠ i, T a i

/-- Left classes with a representative of finite test support. -/
def summableLeft (D : C →+ B) (r : A →+ ErrorGroup D) (T : B →+ I → (S →+ ZMod 2)) :
    AddSubgroup A where
  carrier := {x | ∃ b, reduceErrors D b = r x ∧ HasFiniteSupport (T b)}
  zero_mem' := ⟨0,by rw [map_zero,map_zero],by rw [map_zero];exact hasFiniteSupport_zero⟩
  add_mem' := by
    rintro x y ⟨a,e,u⟩ ⟨b,f,v⟩
    exact ⟨a+b,by rw [map_add,e,f,map_add],by rw [map_add];exact HasFiniteSupport.add u v⟩
  neg_mem' := by
    rintro x ⟨a,e,u⟩
    exact ⟨-a,by rw [map_neg,e,map_neg],by rw [map_neg];exact HasFiniteSupport.neg u⟩

theorem summable_of_zero (x : A) (e : r x = 0) : x ∈ summableLeft D r T :=
  ⟨0,by rw [map_zero,e],by rw [map_zero];exact hasFiniteSupport_zero⟩

/-- Right classes annihilating every summable global correction. -/
def reciprocalRight (D : C →+ B) (T : B →+ I → (S →+ ZMod 2)) : AddSubgroup S where
  carrier := {y | ∀ c, HasFiniteSupport (T (D c)) → totalTest T (D c) y = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun a b c s => by rw [map_add,a c s,b c s,add_zero]
  neg_mem' := fun a c s => by rw [map_neg,a c s,neg_zero]

theorem sum_independent {a b : B} (ha : HasFiniteSupport (T a))
    (hb : HasFiniteSupport (T b)) (e : reduceErrors D a = reduceErrors D b)
    (y : reciprocalRight D T) : totalTest T a y.val = totalTest T b y.val := by
  obtain ⟨c,hc⟩ := (reduce_zero D (a-b)).mp (by rw [map_sub,e,sub_self])
  have hy : ∀ c, HasFiniteSupport (T (D c)) → totalTest T (D c) y.val = 0 := y.property
  have s := hy c (by rw [hc,map_sub];exact HasFiniteSupport.sub ha hb)
  have eq : totalTest T (D c) = totalTest T a - totalTest T b := by
    rw [hc,totalTest,map_sub]
    exact finsum_sub_distrib ha hb
  rw [eq,AddMonoidHom.sub_apply] at s
  exact sub_eq_zero.mp s

theorem sum_choice (x : summableLeft D r T) :
    ∃ b, reduceErrors D b = r x.val ∧ HasFiniteSupport (T b) := x.property

def restrictedValue (D : C →+ B) (r : A →+ ErrorGroup D) (T : B →+ I → (S →+ ZMod 2))
    (x : summableLeft D r T) : reciprocalRight D T →+ ZMod 2 :=
  (totalTest T (Classical.choose (sum_choice D r T x))).domRestrict _

theorem restrictedValue_eq (x : summableLeft D r T) {a} (e : reduceErrors D a = r x.val)
    (h : HasFiniteSupport (T a)) (y : reciprocalRight D T) :
    restrictedValue D r T x y = totalTest T a y.val := by
  obtain ⟨f,k⟩ := Classical.choose_spec (sum_choice D r T x)
  exact sum_independent D T k h (f.trans e.symm) y

def restrictedPair (D : C →+ B) (r : A →+ ErrorGroup D) (T : B →+ I → (S →+ ZMod 2)) :
    summableLeft D r T →+ reciprocalRight D T →+ ZMod 2 :=
  AddMonoidHom.mk' (restrictedValue D r T) (by
    intro x y
    obtain ⟨a,e,h⟩ := sum_choice D r T x
    obtain ⟨b,f,k⟩ := sum_choice D r T y
    have s : reduceErrors D (a+b) = r (x+y).val := by rw [map_add,e,f,AddSubgroup.coe_add,map_add]
    have t : HasFiniteSupport (T (a+b)) := by rw [map_add];exact HasFiniteSupport.add h k
    have u : totalTest T (a+b) = totalTest T a + totalTest T b := by
      rw [totalTest,map_add]
      exact finsum_add_distrib h k
    apply AddMonoidHom.ext
    intro z
    rw [AddMonoidHom.add_apply,restrictedValue_eq D r T _ s t,
      restrictedValue_eq D r T x e h,restrictedValue_eq D r T y f k,u,AddMonoidHom.add_apply])

theorem restrictedPair_zero (x : summableLeft D r T) (z : r x.val = 0) :
    restrictedPair D r T x = 0 := by
  apply AddMonoidHom.ext
  intro y
  have e : reduceErrors D 0 = r x.val := by rw [z,map_zero]
  have k : HasFiniteSupport (T 0) := by rw [map_zero];exact hasFiniteSupport_zero
  exact (restrictedValue_eq D r T x e k y).trans (by simp [totalTest])

end
end CasselsRelations.Arith
