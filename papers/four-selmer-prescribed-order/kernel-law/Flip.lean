import Border
import Mathlib.Algebra.Field.ZMod

/-! Over F₂ the diagonal selects a rank-one correction. -/
open Matrix Finset Module
noncomputable section
namespace FourSelmer.Flip

abbrev F := ZMod 2
abbrev Mat (n : Type) := Matrix n n F
variable {n : Type}

def Alt (A : Mat n) := A.IsSymm ∧ ∀ i, A i i = 0

def changeBy (A : Mat n) (v : n → F) : Mat n :=
  Matrix.of fun i j => A i j + v i * v j

lemma twice (x : F) : x+x=0 := by revert x; decide
lemma square (x : F) : x*x=x := by revert x; decide

lemma change_symm {A : Mat n} (h : A.IsSymm) (v : n → F) : (changeBy A v).IsSymm := by
  ext i j
  simp only [transpose_apply, changeBy, of_apply, h.apply i j, mul_comm (v j) (v i)]

def split (n : Type) : {M : Mat n // M.IsSymm} ≃ {A : Mat n // Alt A} × (n → F) where
  toFun M := (⟨changeBy M.val M.val.diag,change_symm M.property _, by
    intro i; simp [changeBy, square,twice]⟩,M.val.diag)
  invFun p := ⟨changeBy p.1.val p.2, change_symm p.1.property.1 _⟩
  left_inv M := by
    apply Subtype.ext; ext i j
    change M.val i j + _ + _ = _
    rw [add_assoc,twice,add_zero]
  right_inv := by
    rintro ⟨⟨A,ha⟩,v⟩
    have hd : (changeBy A v).diag = v := by ext i; simp [changeBy, ha.2, square]
    apply Prod.ext
    · apply Subtype.ext
      change changeBy (changeBy A v) (changeBy A v).diag = A
      rw [hd]; ext i j; simp only [changeBy,of_apply,add_assoc,twice,add_zero]
    · exact hd

variable [Fintype n]

lemma quad {A : Mat n} (h : Alt A) (x : n → F) : x ⬝ᵥ A *ᵥ x = 0 := by
  classical
  suffices ∀ s : Finset n, ∑ i ∈ s, ∑ j ∈ s, x i * (A i j * x j) = 0 by
    simpa only [dotProduct, mulVec, Finset.mul_sum] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [sum_insert hi, h.2 i,zero_mul,mul_zero,zero_add,sum_add_distrib,ih,add_zero]
    have ht : ∑ j ∈ s, x j * (A j i * x i) = ∑ j ∈ s, x i * (A i j * x j) := by
      refine sum_congr rfl ?_
      intro j _
      rw [h.1.apply]; ring
    rw [ht,twice]

lemma ker_change {A : Mat n} (h : Alt A) (v : n → F) [DecidableEq n] :
    LinearMap.ker (changeBy A v).mulVecLin =
      LinearMap.ker (dotProductEquiv F n v) ⊓ LinearMap.ker A.mulVecLin := by
  have hm (x : n → F) : changeBy A v *ᵥ x = A *ᵥ x + (v ⬝ᵥ x) • v := by
    ext i
    simp only [mulVec, dotProduct,changeBy,of_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,add_mul,sum_add_distrib,sum_mul]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  ext x
  simp only [Submodule.mem_inf,LinearMap.mem_ker,mulVecLin_apply,hm,dotProductEquiv_apply_apply]
  constructor
  · intro hx
    have he := congrArg (fun y => x ⬝ᵥ y) hx
    simp only [dotProduct_add,quad h,dotProduct_smul,smul_eq_mul,dotProduct_comm x v,
      square,zero_add,dotProduct_zero] at he
    exact ⟨he, by simpa [he] using hx⟩
  · rintro ⟨hx,hy⟩; simp [hx,hy]

def nul (A : Mat n) := finrank F (LinearMap.ker A.mulVecLin)

lemma codim {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.Dual K V) (U : Submodule K V) :
    finrank K U = finrank K ↥(LinearMap.ker f ⊓ U) ∨
    finrank K U = finrank K ↥(LinearMap.ker f ⊓ U) + 1 := by
  by_cases he : U ≤ LinearMap.ker f
  · left; rw [inf_eq_right.mpr he]
  · exact Or.inr (Module.Dual.finrank_ker_inf_add_one_backport he).symm

lemma gap {A : Mat n} (h : Alt A) (v : n → F) :
    nul A = nul (changeBy A v) ∨ nul A = nul (changeBy A v) + 1 := by
  classical
  unfold nul
  have t := codim (K := F) (V := n → F) (dotProductEquiv F n v) (LinearMap.ker A.mulVecLin)
  rw [← ker_change h] at t
  exact t

#print axioms split
#print axioms gap
end FourSelmer.Flip
