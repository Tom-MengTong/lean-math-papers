import UnitClass
import CVCover

/-! Lift squareclasses by reduction. If the finite-field solution
lands at a root, lift that root exactly, never a random lift in its
residue class. -/
open FourSelmer.Place FourSelmer.Place.Cover
noncomputable section
namespace FourSelmer.Family.Residue
variable {p : ℕ} [Fact p.Prime] {a u U V : ℤ}

theorem up (hp : p ≠ 2) (ha : (a:ZMod p) ≠ 0)
    (hu : (u:ZMod p) = 0 → u = 0)
    {x : ZMod p} (hx : (u:ZMod p) = a*x^2) :
    ∃ w : ℚ_[p], (u:ℚ_[p]) = a*w^2 := by
  by_cases e : (u:ZMod p) = 0
  · exact ⟨0,by simp [hu e]⟩
  have h : IsSquare (((u*a:ℤ):ℤ_[p]):ℚ_[p]) := by
    apply local_square hp
    · rw [map_intCast,Int.cast_mul]
      exact mul_ne_zero e ha
    · rw [map_intCast,Int.cast_mul,hx]
      exact ⟨(a:ZMod p)*x,by ring⟩
  rw [PadicInt.coe_intCast,Int.cast_mul] at h
  obtain ⟨w,hw⟩ := h
  have hz : a ≠ 0 := fun r => ha (by simp [r])
  have ha' : (a:ℚ_[p]) ≠ 0 := by exact_mod_cast hz
  exact ⟨w/a, by field_simp; rw [hw,sq]⟩

lemma lift_affine (hu : (U:ZMod p) ≠ 0) (hv : (V:ZMod p) ≠ 0)
    (hs : (U:ZMod p)+V ≠ 0) (x : ZMod p) :
    ∃ r : ℤ, (r:ZMod p) = x ∧ (x = 0 → r = 0) ∧
      (x+U = 0 → r+U = 0) ∧ (x-V = 0 → r-V = 0) := by
  by_cases e : x = 0
  · subst x
    exact ⟨0,by simp [hu,hv]⟩
  by_cases f : x+U = 0
  · refine ⟨-U, by rw [Int.cast_neg]; exact (eq_neg_of_add_eq_zero_left f).symm,
      fun h => (e h).elim,fun _ => neg_add_cancel _,?_⟩
    intro g
    exact (hs (by linear_combination f - g)).elim
  by_cases g : x-V = 0
  · exact ⟨V,(sub_eq_zero.mp g).symm,fun h => (e h).elim,fun h => (f h).elim,
      fun _ => sub_self _⟩
  obtain ⟨r,hr⟩ := ZMod.intCast_surjective x
  exact ⟨r,hr,fun h => (e h).elim,fun h => (f h).elim,fun h => (g h).elim⟩

#print axioms up
#print axioms lift_affine
end FourSelmer.Family.Residue
