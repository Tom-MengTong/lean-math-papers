module

public import VisibilityTwins.Tripling
public import VisibilityTwins.Support

@[expose] public section

/-! No local three-torsion on E at three. -/
namespace VisibilityTwins
open WeierstrassCurve Affine PadicInt
open Affine.Point (some)
open scoped Classical

namespace AtThree

def div3 {R : Type*} [CommRing R] (D x : R) :=
  x^4 + 33800*D*x^3 + 4943250*D^2*x^2 - 2036310046875*D^4

lemma integral_x {D : ℤ_[3]} {x : ℚ_[3]} (hp : div3 (D:ℚ_[3]) x = 0) :
    ‖x‖ ≤ 1 := by
  by_contra! h
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have ht : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  let t : ℤ_[3] := ⟨x⁻¹, ht.le⟩
  have he : 1 + 33800*D*t + 4943250*D^2*t^2 - 2036310046875*D^4*t^4 = 0 := by
    apply PadicInt.ext
    push_cast
    change 1 + 33800*(D:ℚ_[3])*x⁻¹ + 4943250*(D:ℚ_[3])^2*(x⁻¹)^2 -
        2036310046875*(D:ℚ_[3])^4*(x⁻¹)^4 = 0
    field_simp
    unfold div3 at hp
    linear_combination hp
  have ht0 := Quartic.kernel.mpr ((norm_lt_one_iff_dvd t).mp ht)
  have := congrArg toZMod he
  simp [ht0] at this

lemma square_27 {r y : ℤ_[3]} (hy : y^2 = 27*r) : toZMod r = 0 := by
  have h₃ : (3:ℤ_[3]) ≠ 0 := by norm_num
  have hdiv (a b : ℤ_[3]) (h : a^2 = 3*b) : ∃ t, a = 3*t := by
    have hr := congrArg toZMod h
    simp only [map_pow, map_mul, map_ofNat] at hr
    reduce_mod_char at hr
    have hr0 : toZMod a = 0 := by simpa using hr
    simpa [dvd_def] using Quartic.kernel.mp hr0
  obtain ⟨t,rfl⟩ := hdiv y (9*r) (by linear_combination hy)
  have ht : t^2 = 3*r := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h₃)
    linear_combination hy
  obtain ⟨s,rfl⟩ := hdiv t r ht
  have he : r = 3*s^2 := by
    apply mul_left_cancel₀ h₃
    linear_combination -ht
  rw [he,map_mul,map_ofNat]
  reduce_mod_char

set_option maxHeartbeats 500000 in
lemma no_integral {D x y : ℤ_[3]} (hD : toZMod D = 2) (hp : div3 D x = 0)
    (hy : y^2 = x*(x^2+25350*D*x+2471625*D^2)) : False := by
  have h0 : toZMod x = 0 := by
    have h₁ := congrArg toZMod hp
    have h₂ := congrArg toZMod hy
    simp only [div3,map_zero,map_mul,map_add,map_sub,map_pow,map_ofNat,hD] at h₁ h₂
    reduce_mod_char at h₁ h₂
    generalize toZMod x = a, toZMod y = b at *
    revert h₁ h₂
    clear * - a b
    revert a b
    decide
  obtain ⟨z,hz⟩ := Quartic.kernel.mp h0
  norm_num at hz
  rw [hz] at hp hy
  have hz' : 3*z^4 + 33800*D*z^3 + 1647750*D^2*z^2 - 75418890625*D^4 = 0 := by
    apply mul_left_cancel₀ (by norm_num : (27:ℤ_[3]) ≠ 0)
    unfold div3 at hp
    linear_combination hp
  have hn := square_27 (y:=y) (r:=z*(z^2+8450*D*z+274625*D^2)) (by linear_combination hy)
  have he := congrArg toZMod hz'
  simp only [map_zero,map_mul,map_add,map_sub,map_pow,map_ofNat,hD] at he hn
  reduce_mod_char at he hn
  generalize toZMod z = a at he hn
  revert he hn
  clear * - a
  revert a
  decide

lemma no_point {D : ℤ_[3]} (hD : toZMod D = 2) {x y : ℚ_[3]}
    (h : (E (D:ℚ_[3])).Nonsingular x y) :
    (3:ℕ) • some x y h ≠ 0 := by
  intro h3
  have hp := (triple_some h).mp h3
  have he : div3 (D:ℚ_[3]) x = 0 := by
    unfold psi at hp
    unfold div3
    linear_combination hp / 3
  let X : ℤ_[3] := ⟨x,integral_x he⟩
  let R := X*(X^2+25350*D*X+2471625*D^2)
  have hy := (equation ..).mp h.1
  have hi := Quartic.integral_square (p:=3) (d:=1) (by decide) y R
    (by rw [Int.cast_one,one_mul]; exact hy)
  exact no_integral (x:=X) (y:=⟨y,hi⟩) hD (PadicInt.ext he) (PadicInt.ext hy)

end AtThree

theorem Input.no_three_torsion (i : Input)
    (P : (E (i.D:ℚ_[3])).Point) (hp : (3:ℕ) • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hr : toZMod (i.D:ℤ_[3]) = 2 := by
      rw [map_intCast, ← ZMod.intCast_mod]
      have he : i.D % 3 = 2 := by have := i.D_residues.1; omega
      change ((i.D % 3 : ℤ) : ZMod 3) = 2
      rw [he]; decide
    exact (AtThree.no_point (D:=(i.D:ℤ_[3])) hr h hp).elim

end VisibilityTwins
