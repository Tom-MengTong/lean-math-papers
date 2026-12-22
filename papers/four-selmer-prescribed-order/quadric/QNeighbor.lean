import QFreq
/-! Adjacent denominators in the finite Farey dissection. Only the
inverse residue, in the interval (P-l,P], fixes the right denominator. -/
open Finset
namespace FourSelmer.Arc.Farey
noncomputable section
abbrev Den (P : ℕ) := ↥(Icc 1 P)
variable {P : ℕ}
lemma den_pos (l : Den P) : 0 < l.val := (mem_Icc.mp l.property).1
lemma den_le (l : Den P) : l.val ≤ P := (mem_Icc.mp l.property).2
instance denNe (l : Den P) : NeZero l.val := ⟨(den_pos l).ne'⟩

abbrev Center (P : ℕ) := Σ l : Den P, (ZMod l.val)ˣ
def step (l : Den P) (a : (ZMod l.val)ˣ) : Den P :=
  ⟨P - ((P:ZMod l.val) + ↑a⁻¹).val, by
    have := ((P:ZMod l.val) + ↑a⁻¹).val_lt
    have := den_le l
    exact mem_Icc.mpr (by omega)⟩

lemma step_big (l : Den P) (a : (ZMod l.val)ˣ) : P < l.val + (step l a).val := by
  have := ((P:ZMod l.val) + ↑a⁻¹).val_lt
  simp only [step]
  omega

lemma step_res (l : Den P) (a : (ZMod l.val)ˣ) :
    ((step l a).val : ZMod l.val) = - ↑a⁻¹ := by
  have ht := ((P:ZMod l.val) + ↑a⁻¹).val_lt.le.trans (den_le l)
  rw [step,Nat.cast_sub ht,ZMod.natCast_zmod_val]; ring

lemma step_coprime (l : Den P) (a : (ZMod l.val)ˣ) :
    (step l a).val.Coprime l.val := by
  rw [← ZMod.isUnit_iff_coprime,step_res]
  exact a⁻¹.isUnit.neg

lemma step_unique (l d : Den P) (a : (ZMod l.val)ˣ) (h : P < l.val+d.val)
    (he : (d.val:ZMod l.val) = - ↑a⁻¹) : step l a = d := by
  have ht := den_le d
  have hz : (P:ZMod l.val) + ↑a⁻¹ = ↑(P-d.val) := by
    rw [Nat.cast_sub ht,he]; ring
  apply Subtype.ext
  simp only [step,hz,ZMod.val_natCast_of_lt (show P - d.val < l.val by omega)]
  omega

def back (l : Den P) (a : (ZMod l.val)ˣ) : (ZMod (step l a).val)ˣ :=
  -(ZMod.unitOfCoprime l.val (step_coprime l a).symm)⁻¹

lemma back_inv (l : Den P) (a : (ZMod l.val)ˣ) :
    (↑(back l a)⁻¹ : ZMod (step l a).val) = - (l.val:ZMod (step l a).val) := by
  simp [back,ZMod.coe_unitOfCoprime]

lemma step_back (l : Den P) (a : (ZMod l.val)ˣ) : step (step l a) (back l a) = l := by
  refine step_unique _ _ _ (by rw [add_comm]; exact step_big l a) ?_
  rw [back_inv,neg_neg]

def reflectC (x : Center P) : Center P := ⟨step x.1 x.2, back x.1 x.2⟩

lemma reflect_pair (l d : Den P) (a : (ZMod l.val)ˣ) (b : (ZMod d.val)ˣ)
    (h : step l a = d) (hb : (↑b⁻¹ : ZMod d.val) = - l.val) :
    reflectC ⟨l,a⟩ = ⟨d,b⟩ := by
  subst d
  have he : (back l a)⁻¹ = b⁻¹ := Units.ext ((back_inv _ _).trans hb.symm)
  have : back l a = b := inv_injective he
  simp [reflectC,this]

lemma reflect_inv : Function.Involutive (reflectC (P:=P)) := by
  rintro ⟨l,a⟩
  exact reflect_pair _ _ _ _ (step_back l a) (by rw [step_res,neg_neg])

def mirrorC (x : Center P) : Center P := ⟨x.1,-x.2⟩
lemma mirror_inv : Function.Involutive (mirrorC (P:=P)) := by
  rintro ⟨l,a⟩
  have he : - -a = a := Units.ext (by rw [Units.val_neg,Units.val_neg,neg_neg])
  exact congrArg (fun x => (⟨l,x⟩ : Center P)) he

def neighbor (P : ℕ) : Center P ≃ Center P :=
  (reflect_inv.toPerm _).trans (mirror_inv.toPerm _)

#print axioms neighbor
end
end FourSelmer.Arc.Farey
