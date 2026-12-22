import RCSym
import OldNorm
import InternalReads
import FormRestriction
import Mathlib.Algebra.Module.ZMod

/-! Symmetry turns the elementary multiplicativity in the target
into linearity in the source. No Selmer pairing is given. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace FourSelmer.Reduction
open scoped Classical
noncomputable section
namespace FourSelmer.Place.Recip
variable {h n : ℕ} {Q : Finset ℕ} {m : List ℕ} {D : ℚ}
    {X : Type} [AddCommGroup X] [Module Bit X] {L : X → Finset ℕ}

lemma has_empty (hd : D ≠ 0) : Has (modulus ∅) D := by
  have e : ((D+1)/2)^2 - (modulus ∅:ℚ)*((D-1)/2)^2 = D := by
    rw [show modulus ∅ = 1 by simp [modulus],Nat.cast_one]; ring
  exact ⟨⟨_,_,e.symm ▸ hd⟩,e⟩

structure Axis (m : List ℕ) (D : ℚ) (L : X → Finset ℕ) : Prop where
  sub : ∀ x, L x ⊆ m.toFinset
  norms : ∀ x, Has (modulus (L x)) D
  labels : ∀ x y, ∃ r : ℕ, modulus (L x) * modulus (L y) = modulus (L (x+y)) * r^2

def value (D : ℚ) (I J : Finset ℕ) : Bit :=
  bitOf ((select (modulus I) D).product choices (modulus J))

lemma value_sign (D : ℚ) (I : Finset ℕ) {J : Finset ℕ} (hj : Allowed J) :
    sgn (value D I J) = (select (modulus I) D).product choices (modulus J) :=
  of_square (Point.product_square _ _ hj.nz)

variable (H : Pool8 h Q) (hm : m ∈ tuples n Q) (R : Axis m D L)
include H hm R

omit [Module Bit X] in
lemma Axis.symm (x y : X) : value D (L x) (L y) = value D (L y) (L x) := by
  unfold value
  rw [exchange_sign H hm (R.sub x) (R.sub y) _ (select (modulus (L y)) D)
    ((R.norms x).spec.trans (R.norms y).spec.symm) choices choices]

omit [Module Bit X] in
lemma Axis.add (x y z : X) :
    value D (L x) (L (y+z)) = value D (L x) (L y) + value D (L x) (L z) := by
  obtain ⟨r,e⟩ := R.labels y z
  have h1 := allowed H hm (R.sub y)
  have h2 := allowed H hm (R.sub z)
  have h3 := allowed H hm (R.sub (y+z))
  have hr : r ≠ 0 := fun g => mul_ne_zero h1.nz h2.nz
    (e.trans (by rw [g]; simp))
  apply Pick.sgn_inj
  rw [sgn_add,value_sign _ _ h1,value_sign _ _ h2,value_sign _ _ h3,
    ←Point.product_target _ _ h1.nz h2.nz,e,sq,Point.product_target _ _ h3.nz (mul_ne_zero hr hr),
    Point.product_target _ _ hr hr,Point.product_square _ _ hr,mul_one]

theorem Axis.form : ∃ V : forms Bit X, ∀ x y, V.val x y = value D (L x) (L y) := by
  let row (x : X) : X →ₗ[Bit] Bit :=
    AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' (fun y => value D (L x) (L y))
      (Axis.add H hm R x))
  have add : ∀ x y : X, row (x+y) = row x + row y := by
    intro x y
    ext z
    change value D (L (x+y)) (L z) = value D (L x) (L z) + value D (L y) (L z)
    rw [Axis.symm H hm R (x+y) z,Axis.add H hm R,Axis.symm H hm R z x,Axis.symm H hm R z y]
  refine ⟨⟨AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' row add),?_⟩,fun _ _ => rfl⟩
  intro x
  change value D (L x) (L x) = 0
  rw [value,alternating _ _ (allowed H hm (R.sub x)).nz]
  simp [bitOf]

#print axioms Axis.form
end FourSelmer.Place.Recip
