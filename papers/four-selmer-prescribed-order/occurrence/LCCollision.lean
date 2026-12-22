import LCLift
import LCFour

/-! The case where precisely the two coordinates carrying the same
unit squareclass collide. The argument works at arbitrary depth.
Translating all squares into squares by a nonzero element of a prime
field would imply every element is a square. -/
open FourSelmer.Place FourSelmer.Place.Cover
noncomputable section
namespace FourSelmer.Family.Residue
variable {p : ℕ} [Fact p.Prime] {a U V : ℤ}

lemma avoid_square {a u : ZMod p} (ha : ¬ IsSquare a) (hu : u ≠ 0) :
    ∃ z : ℤ, ¬ IsSquare ((z:ZMod p)^2+u) := by
  by_contra! h
  have r (n : ℕ) : IsSquare ((n:ZMod p)*u) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨z,hz⟩ := ZMod.intCast_surjective x
      rw [Nat.cast_succ,add_mul,one_mul,hx,←sq,←hz]
      exact h z
  apply ha
  simpa only [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hu] using r (a/u).val

lemma avoid_solve (hp : p ≠ 2) (ha : (a:ZMod p) ≠ 0) (hs : ¬ IsSquare (a:ZMod p))
    (hu : (U:ZMod p) ≠ 0) (hv : (V:ZMod p) = 0) :
    ∃ x y z : ℚ_[p], z^2+U = a*x^2 ∧ z^2+U+V = a*y^2 := by
  obtain ⟨z,hz⟩ := avoid_square hs hu
  have he := (quadraticChar_neg_one_iff_not_isSquare.mpr hs).trans
    (quadraticChar_neg_one_iff_not_isSquare.mpr hz).symm
  have hn : (z:ZMod p)^2 + U ≠ 0 := fun e => hz (e ▸ IsSquare.zero)
  obtain ⟨w,hw⟩ := same_char ha hn he
  obtain ⟨x,hx⟩ := up hp ha (u:=z^2+U)
    (by simp [hn]) (x:=w) (by simpa using hw)
  obtain ⟨y,hy⟩ := up hp ha (u:=z^2+U+V)
    (by simp [hn,hv]) (x:=w) (by simpa [hv] using hw)
  exact ⟨x,y,z,by push_cast at hx; exact hx,by push_cast at hy; exact hy⟩

lemma square_up (hp : p ≠ 2) (ha : (a:ZMod p) ≠ 0)
    (hs : IsSquare (a:ZMod p)) : IsSquare (a:ℚ_[p]) := by
  rw [←PadicInt.coe_intCast]
  apply local_square hp <;> rwa [map_intCast]

lemma to_inverse {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (h : IsSquare a) :
    ∃ x, 1 = a*x^2 := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x⁻¹,by rw [inv_pow,sq,←hx,mul_inv_cancel₀ ha]⟩

theorem left_collision (hp : p ≠ 2) (ha : (a:ZMod p) ≠ 0)
    (hu : (U:ZMod p) = 0) (hv : (V:ZMod p) ≠ 0) :
    Nonempty (Sol (U:ℚ_[p]) V a a 1) := by
  by_cases hs : IsSquare (a:ZMod p)
  · have h : a ≠ 0 := fun e => ha (by simp [e])
    obtain ⟨x,hx⟩ := to_inverse (by exact_mod_cast h : (a:ℚ_[p]) ≠ 0) (square_up hp ha hs)
    exact ⟨infinity _ _ hx hx (x:=x) (z:=1) (by simp)⟩
  obtain ⟨x,y,z,hx,hy⟩ := avoid_solve hp ha hs hv hu
  exact ⟨affine hx hy (z:=z) (by ring)⟩

theorem right_collision (hp : p ≠ 2) (ha : (a:ZMod p) ≠ 0)
    (hu : (U:ZMod p) ≠ 0) (hv : (V:ZMod p) = 0) :
    Nonempty (Sol (U:ℚ_[p]) V a 1 a) := by
  by_cases hs : IsSquare (a:ZMod p)
  · have h : a ≠ 0 := fun e => ha (by simp [e])
    obtain ⟨x,hx⟩ := to_inverse (by exact_mod_cast h : (a:ℚ_[p]) ≠ 0) (square_up hp ha hs)
    exact ⟨infinity _ _ hx (y:=1) (by simp) hx⟩
  obtain ⟨x,z,y,hx,hz⟩ := avoid_solve (U:=-U) (V:=-V) hp ha hs
    (by simpa) (by simp [hv])
  rw [Int.cast_neg] at hx
  rw [Int.cast_neg,Int.cast_neg] at hz
  exact ⟨affine hx (y:=y) (by ring) (by simpa [sub_eq_add_neg] using hz)⟩

#print axioms left_collision
#print axioms right_collision
end FourSelmer.Family.Residue
