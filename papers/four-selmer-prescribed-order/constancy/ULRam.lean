import ULField
import MixedRamEval

/-! The choice of the two roots at a ramified source prime only
changes the apparent diagonal reading by signs or conjugation. -/
noncomputable section
namespace FourSelmer.Place.Constancy
variable {p : ℕ} [f : Fact p.Prime] {d b x x' y y' z z' : ℚ_[p]}

lemma not_square : ¬IsSquare (p:ℚ_[p]) := by
  rintro ⟨u,hu⟩
  exact ram_no_unit f.out.squarefree (dvd_refl _) (x:=u) (y:=1)
    (by rw [mul_one,hu,sq]) (norm_one)

lemma same_units (e : y^2 - p*x^2 = d) (e' : y'^2 - p*x'^2 = d)
    (h : ‖d/p‖ = 1) :
    ∃ a c : ℤ_[p], (a:ℚ_[p]) = x ∧ (c:ℚ_[p]) = x' ∧ ‖x‖ = 1 ∧ ‖x'‖ = 1 ∧
      (PadicInt.toZMod a)^2 = (PadicInt.toZMod c)^2 := by
  have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr f.out.ne_zero
  have hz : ‖-(d/p)‖ = 1 := by rw [norm_neg,h]
  have step {u v : ℚ_[p]} (hu : u^2 - p*v^2 = d) : ‖v‖ = 1 :=
    ram_bound_quot f.out.squarefree (dvd_refl _) hz (x:=u)
      (by rw [sub_neg_eq_add,mul_add,mul_div_cancel₀ _ hp]; linear_combination hu)
  have hx := step e
  have hx' := step e'
  obtain ⟨a,rfl⟩ := integral hx.le
  obtain ⟨c,rfl⟩ := integral hx'.le
  obtain ⟨t,ht,_⟩ := show ∃ t : ℤ_[p], (t:ℚ_[p]) = -(d/p) ∧ ‖(t:ℚ_[p])‖ = 1 from by
    obtain ⟨t,r⟩ := integral hz.le
    exact ⟨t,r,r.symm ▸ hz⟩
  have aux {v : ℤ_[p]} {u : ℚ_[p]} (hu : u^2 - p*(v:ℚ_[p])^2 = d) :
      (PadicInt.toZMod v)^2 = PadicInt.toZMod t := by
    by_contra he
    rw [←map_pow] at he
    have hu' := unit_sub he
    rw [PadicInt.coe_pow,ht] at hu'
    exact ram_no_unit f.out.squarefree (dvd_refl _) (x:=u)
      (by rw [sub_neg_eq_add,mul_add,mul_div_cancel₀ _ hp]; linear_combination hu) hu'
  exact ⟨a,c,rfl,rfl,hx,hx',(aux e).trans (aux e').symm⟩

lemma conjugate (hb : b ≠ 0) (e : H p (x^2-z^2) b = 1) (i : x-z ≠ 0) :
    H p (x+z) b = H p (x-z) b := by
  rw [sq_sub_sq,H_mul] at e
  exact equal_of_product hb i e

lemma orient_sign (hp : p ≠ 2) (hb : b ≠ 0) (hm : H p (-1) b = 1)
    {u v a c : ℤ_[p]} (hx : (PadicInt.toZMod u)^2 = (PadicInt.toZMod a)^2)
    (hz : (PadicInt.toZMod v)^2 = (PadicInt.toZMod c)^2)
    (hi : ‖(u:ℚ_[p])-v‖ = 1)
    (eq : H p ((a:ℚ_[p])+c) b = H p ((a:ℚ_[p])-c) b) :
    H p ((u:ℚ_[p])-v) b = H p ((a:ℚ_[p])-c) b := by
  rw [←PadicInt.coe_sub] at hi ⊢
  have h := unit_red hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with ix|ix <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with iz|iz
  · have e : PadicInt.toZMod (u-v) = PadicInt.toZMod (a-c) := by rw [map_sub,map_sub,ix,iz]
    rw [same_class hp h e hb,PadicInt.coe_sub]
  · have e : PadicInt.toZMod (u-v) = PadicInt.toZMod (a+c) := by
      rw [map_sub,map_add,ix,iz,sub_neg_eq_add]
    rw [same_class hp h e hb,PadicInt.coe_add,eq]
  · have e : PadicInt.toZMod (u-v) = PadicInt.toZMod (-(a+c)) := by
      rw [map_sub,map_neg,map_add,ix,iz]; ring
    rw [same_class hp h e hb,PadicInt.coe_neg,negate hm,PadicInt.coe_add,eq]
  · have e : PadicInt.toZMod (u-v) = PadicInt.toZMod (-(a-c)) := by
      rw [map_sub,map_neg,map_sub,ix,iz]; ring
    rw [same_class hp h e hb,PadicInt.coe_neg,negate hm,PadicInt.coe_sub]

#print axioms orient_sign
#print axioms same_units
end FourSelmer.Place.Constancy
