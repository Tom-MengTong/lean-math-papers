import MarkedSha

/-! Restrict a form on the full 2-Selmer group to a chart.
The two dropped directions must be radical, and no other nullity or
dimension assumption is made. -/
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
namespace FourSelmer.Chart.Mark
variable {S H : Type} [AddCommGroup S] [AddCommGroup H] [Module F S]
  {i : S →+ H} {a b : ℕ} (m : Mark S H i a b) (B : forms F S)

def sectionMap : Space a b →ₗ[F] S :=
  AddMonoidHom.toZModLinearMap 2 (m.rep.toAddMonoidHom.comp (AddMonoidHom.inr _ _))

def restriction : Form a b :=
  ⟨LinearMap.BilinForm.comp B.val m.sectionMap m.sectionMap, fun x => B.property (m.sectionMap x)⟩

lemma restrict_eval (x y : Space a b) :
    (m.restriction B).val x y = B.val (m.rep (0,x)) (m.rep (0,y)) := rfl

variable (kill : ∀ x, i x = 0 → B.val x = 0)
include kill in
lemma restrict_all (t u : Vec 2) (x y : Space a b) :
    B.val (m.rep (t,x)) (m.rep (u,y)) = (m.restriction B).val x y := by
  rw [show (t,x) = (t,(0 : Space a b)) + (0,x) by simp,
    show (u,y) = (u,(0 : Space a b)) + (0,y) by simp,
    map_add,map_add,map_add,kill _ (m.unit _),zero_add, map_add,
    polar B _ (m.rep (u,0)),kill _ (m.unit _),LinearMap.zero_apply,zero_add]
  rfl

include kill in
lemma restrict_count :
    Nat.card (LinearMap.ker B.val) = 4 * Nat.card (radical (m.restriction B)) := by
  let T := fun x : marked a b => ∀ y, (m.restriction B).val x.2 y = 0
  have ht (x : marked a b) : T x ↔ m.rep x ∈ LinearMap.ker B.val := by
    rcases x with ⟨t,x⟩
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      ext y
      obtain ⟨⟨u,y⟩,rfl⟩ := m.rep.surjective y
      exact (m.restrict_all B kill t u x y).trans (h y)
    · intro h y
      rw [←m.restrict_all B kill t 0 x y,h]
      rfl
  let e : {x : marked a b // T x} ≃ LinearMap.ker B.val :=
    Equiv.subtypeEquiv m.rep.toEquiv ht
  let e' : {x : marked a b // T x} ≃ Vec 2 × radical (m.restriction B) :=
    { toFun := fun x => (x.val.1,⟨x.val.2,x.property⟩)
      invFun := fun x => ⟨(x.1,x.2.val),x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e,Nat.card_congr e',Nat.card_prod]
  simp [Vec,F]

#print axioms restrict_count
end FourSelmer.Chart.Mark
