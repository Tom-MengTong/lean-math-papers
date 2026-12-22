import PXAlgebra

/-! Dimensions in a product of local spaces. Projection commutes with
this product, so one need only compute an index at one place at a time. -/
noncomputable section
open Module LinearMap FourSelmer.Flip
namespace FourSelmer.Signed

section
variable {I : Type} {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module F (U i)]
  (T : ∀ i, Submodule F (U i × U i))

def rows : Submodule F ((∀ i, U i) × (∀ i, U i)) where
  carrier := {z | ∀ i, (z.1 i,z.2 i) ∈ T i}
  zero_mem' i := (T i).zero_mem
  add_mem' := fun h k i => (T i).add_mem (h i) (k i)
  smul_mem' := fun c _ h i => (T i).smul_mem c (h i)

def rowsEquiv : rows T ≃ ∀ i, T i where
  toFun z i := ⟨(z.val.1 i,z.val.2 i),z.property i⟩
  invFun w := ⟨(fun i => (w i).val.1,fun i => (w i).val.2),fun i => (w i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma rows_project (x : ∀ i, U i) : x ∈ image (rows T) ↔ ∀ i, x i ∈ image (T i) := by
  constructor
  · rintro ⟨z,hz,rfl⟩ i
    exact ⟨_,hz i,rfl⟩
  intro hx
  have a (i : I) : ∃ y : U i, (x i,y) ∈ T i := by
    obtain ⟨⟨u,v⟩,h,e⟩ := hx i
    change u = x i at e
    subst u
    exact ⟨_,h⟩
  choose y hy using a
  exact ⟨(x,y),hy,rfl⟩

def projectEquiv : image (rows T) ≃ ∀ i, image (T i) where
  toFun z i := ⟨z.val i,(rows_project T _).mp z.property i⟩
  invFun w := ⟨fun i => (w i).val,(rows_project T _).mpr (fun i => (w i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [∀ i, Finite (U i)]

lemma count_exp (V : Type) [AddCommGroup V] [Module F V] [Finite V] :
    Nat.card V = 2 ^ finrank F V := by
  rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod]

lemma sum_pi (V : Type) [AddCommGroup V] [Module F V] [Finite V]
    (f : V ≃ ∀ i, U i) : finrank F V = ∑ i, finrank F (U i) := by
  apply GroupType.degree
  rw [Nat.card_congr f,Nat.card_pi,Finset.prod_congr rfl (fun i _ => count_exp (U i)),Finset.prod_pow_eq_pow_sum]

theorem full_rows (h : ∀ i, finrank F (T i) = finrank F (U i)) :
    finrank F (rows T) = finrank F (∀ i, U i) := by
  rw [sum_pi _ (rowsEquiv T),sum_pi _ (Equiv.refl (∀ i, U i))]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem projected_rows : finrank F (image (rows T)) = ∑ i, finrank F (image (T i)) :=
  sum_pi _ (projectEquiv T)

end

#print axioms full_rows
#print axioms projected_rows
end FourSelmer.Signed
