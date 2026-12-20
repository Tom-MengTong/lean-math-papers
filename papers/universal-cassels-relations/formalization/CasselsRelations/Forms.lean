module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Algebra.BigOperators.Fin
public import CasselsRelations.Separation

@[expose] public section

/-! Alternating forms in characteristic two. The coordinates are the strictly
upper triangular entries. We check both injectivity and surjectivity. -/
namespace CasselsRelations
noncomputable section
open Module

abbrev Vec (n : ℕ) := Fin n → F
abbrev Mix (n r : ℕ) := Vec n →ₗ[F] Vec r →ₗ[F] F

def alternating (n : ℕ) : Submodule F (Mix n n) where
  carrier := {B | ∀ x, B x x = 0}
  zero_mem' := by intro x; rfl
  add_mem' := by
    intro A B hA hB x
    simp only [LinearMap.add_apply,hA x,hB x, add_zero]
  smul_mem' := by
    intro c A hA x
    simp only [LinearMap.smul_apply,hA x,smul_zero]

abbrev Alt (n : ℕ) := ↥(alternating n)
abbrev Slot (n : ℕ) := Σ j : Fin n, Fin j.val
variable {n r : ℕ}

def entry (n : ℕ) : Alt n →ₗ[F] (Slot n → F) where
  toFun B := fun ⟨j,i⟩ => B.val (Pi.single (i.castLT (i.isLt.trans j.isLt)) 1) (Pi.single j 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_injective (n : ℕ) : Function.Injective (entry n) := by
  intro B C h
  apply Subtype.ext
  have alt : LinearMap.IsAlt B.val := B.property
  have altC : LinearMap.IsAlt C.val := C.property
  have up (i j : Fin n) (lt : i < j) :
      B.val (Pi.single i 1) (Pi.single j 1) = C.val (Pi.single i 1) (Pi.single j 1) :=
    congrFun h ⟨j,⟨i.val,lt⟩⟩
  apply (Pi.basisFun F (Fin n)).ext
  intro i
  apply (Pi.basisFun F (Fin n)).ext
  intro j
  simp only [Pi.basisFun_apply]
  change B.val (Pi.single i 1) (Pi.single j 1) = C.val (Pi.single i 1) (Pi.single j 1)
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact up i j lt
  · rw [B.property _,C.property _]
  · rw [← alt.neg, up j i gt, altC.neg]

def upper (z : Slot n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if h : i.val < j.val then z ⟨j,⟨i.val,h⟩⟩ else 0

theorem entry_surjective (n : ℕ) : Function.Surjective (entry n) := by
  intro z
  let B : Mix n n := Matrix.toBilin' (upper z)
  refine ⟨⟨B - B.flip, fun x => sub_self (B x x)⟩, ?_⟩
  funext ⟨j,i⟩
  let a := i.castLT (i.isLt.trans j.isLt)
  change (B - B.flip) (Pi.single a 1) (Pi.single j 1) = _
  rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply]
  have lt : a.val < j.val := i.isLt
  simp only [B, Matrix.toBilin'_single, upper, Matrix.of_apply,
    dite_eq_left lt, dite_eq_right (not_lt_of_ge lt.le), sub_zero]
  rfl

theorem dim_alt (n : ℕ) : finrank F (Alt n) = n.choose 2 := by
  let e := LinearEquiv.ofBijective (entry n) ⟨entry_injective n,entry_surjective n⟩
  rw [e.finrank_eq, finrank_pi, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Nat.choose_two_right]

theorem dim_mix (n r : ℕ) : finrank F (Mix n r) = n*r := by
  simp [Mix,Vec,finrank_linearMap]

/-- Three added rows in Proposition 4.2. -/
theorem triple (a b c d : F) :
    a*c + b*d + (a+b)*(c+d) = a*d + b*c := by
  calc
    _ = a*c + a*c + (b*d + b*d) + (a*d + b*c) := by ring
    _ = _ := by rw [twice,twice,zero_add,zero_add]

/-- Four evaluations before descent to the squareclass quotient in Lemma 4.1. -/
theorem quartet (x y a b c d : F) :
    x*y + (x+a)*(y+c) + (x+b)*(y+d) + (x+a+b)*(y+c+d) = a*d + b*c := by
  calc
    _ = (x*y+x*y)+(x*y+x*y)+(x*c+x*c)+(a*y+a*y)+(x*d+x*d)+(b*y+b*y) +
        (a*c+b*d+(a+b)*(c+d)) := by ring
    _ = _ := by simp only [twice,zero_add,triple]

/-- An extra epsilon term in the last restriction cancels by isotropy.
Here a,b are the two epsilon evaluations, t is the old-prime bit. -/
theorem correction (z u a b t : F) (iso : u + a*b = 0) :
    z + t*u + (t*a)*(t*b) = z := by
  have h : t*t = t := by revert t; decide
  calc
    _ = z + t*u + t*t*(a*b) := by ring
    _ = z + t*(u + a*b) := by rw [h,mul_add,add_assoc]
    _ = z := by rw [iso,mul_zero,add_zero]

end
end CasselsRelations
