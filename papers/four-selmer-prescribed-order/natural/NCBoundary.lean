import NBPrimary

/-! For split two-torsion the connecting cocycle at a group element
is independent of the chosen half. At an involution its value is an
idempotent endomorphism over F₂. -/
open FourSelmer.Favored
noncomputable section
namespace FourSelmer.Boundary
variable {G M : Type} [AddCommGroup M] {A : G → M →+ M}

def value (h : Action A) (σ : G) (y : two M) : two M := by
  let x := (h.half y.val).choose
  have e : (2:ℕ) • x = y.val := (h.half _).choose_spec
  refine ⟨A σ x - x,two_iff.mpr ?_⟩
  rw [smul_sub,←map_nsmul,e,h.split _ _ y.property,sub_self]

theorem eval (h : Action A) (σ : G) {y : two M} {x : M} (d : (2:ℕ) • x = y.val) :
    (value h σ y).val = A σ x - x := by
  let z := (h.half y.val).choose
  have e : (2:ℕ) • z = y.val := (h.half _).choose_spec
  have t := h.split σ (z-x) (two_iff.mpr (by rw [smul_sub,d,e,sub_self]))
  rw [map_sub] at t
  change A σ z - z = A σ x - x
  rw [sub_eq_iff_eq_add.mp t]
  abel

def delta (h : Action A) (σ : G) : two M →+ two M where
  toFun := value h σ
  map_zero' := by
    apply Subtype.ext
    rw [eval h σ (x:=0) (smul_zero _),map_zero,sub_self,AddSubgroup.coe_zero]
  map_add' a b := by
    obtain ⟨x,p⟩ := h.half a.val
    obtain ⟨y,q⟩ := h.half b.val
    have t : (2:ℕ) • (x+y) = (a+b).val := by rw [smul_add,p,q,AddSubgroup.coe_add]
    apply Subtype.ext
    rw [eval h σ t,AddSubgroup.coe_add,eval h σ p,eval h σ q,map_add]
    abel

lemma lift_eval (h : Action A) (σ : G) {y : two M} {x : M} (d : (2:ℕ) • x = y.val) :
    (delta h σ y).val = A σ x - x := eval h σ d

theorem project (h : Action A) {σ : G} (j : ∀ x, A σ (A σ x) = x) (y : two M) :
    delta h σ (delta h σ y) = delta h σ y := by
  obtain ⟨x,p⟩ := h.half y.val
  obtain ⟨z,q⟩ := h.half x
  have t : (2:ℕ) • (A σ z - z) = (delta h σ y).val := by
    rw [smul_sub,←map_nsmul,q,lift_eval h σ p]
  have e := two_iff.mp (delta h σ y).property
  rw [two_nsmul] at e
  apply Subtype.ext
  refine Eq.trans ?_ (neg_eq_of_add_eq_zero_left e)
  rw [lift_eval h σ t,map_sub,j,←t,two_nsmul]
  abel

theorem moves (h : Action A) (g : NoFour A) (y : two M) (n : y ≠ 0) :
    ∃ σ, delta h σ y ≠ 0 ∧ delta h σ y ≠ y := by
  by_contra! f
  obtain ⟨x,d⟩ := h.half y.val
  have p := two_iff.mp y.property
  refine n (Subtype.ext (d.symm.trans (g x ?_ ?_)))
  · rw [show (4:ℕ)=2*2 by rfl,mul_smul,d,p]
  intro σ
  apply sign_of_mem d p
  rw [←lift_eval h σ d]
  by_cases a : delta h σ y = 0
  · exact Or.inl (congrArg Subtype.val a)
  exact Or.inr (congrArg Subtype.val (f σ a))

#print axioms project
#print axioms moves
end FourSelmer.Boundary
