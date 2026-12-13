module

public import VisibilityTwins.Quartic
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-! Strict growth of the 2-adic x-norm under doubling in good coordinates.
The reduction has no affine point with x = 1. -/
namespace VisibilityTwins.Growth
open PadicInt

variable {X Y X' : ℚ_[2]} {A B C : ℤ_[2]}

def curve {R : Type*} [CommRing R] (a b c x y : R) :=
  y^2 + x*y = x^3-a*x^2+b*x+c

def den {R : Type*} [CommRing R] (a b c x : R) :=
  4*x^3+(1-4*a)*x^2+4*b*x+4*c

def num {R : Type*} [CommRing R] (a b c x : R) :=
  x^4-2*b*x^2-8*c*x+b^2-(1-4*a)*c

lemma unit_norm {u : ℤ_[2]} (h : toZMod u = 1) : ‖(u:ℚ_[2])‖ = 1 := by
  rw [norm_coe]
  refine (PadicInt.norm_le_one u).eq_or_lt.resolve_right fun hh => ?_
  exact one_ne_zero (h.symm.trans (Quartic.kernel.mpr ((norm_lt_one_iff_dvd u).mp hh)))

lemma integral_y {x : ℤ_[2]} (he : curve (A:ℚ_[2]) B C x Y) : ‖Y‖ ≤ 1 := by
  by_contra! h
  have hy : Y ≠ 0 := norm_pos_iff.mp (by linarith)
  have ht : ‖Y⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  let t : ℤ_[2] := ⟨Y⁻¹,ht.le⟩
  have hm : 1+x*t = (x^3-A*x^2+B*x+C)*t^2 := by
    apply PadicInt.ext
    change 1+(x:ℚ_[2])*Y⁻¹ =
      ((x:ℚ_[2])^3-A*(x:ℚ_[2])^2+B*(x:ℚ_[2])+C)*(Y⁻¹)^2
    field_simp
    unfold curve at he
    linear_combination he
  have h0 := Quartic.kernel.mpr ((norm_lt_one_iff_dvd t).mp ht)
  have := congrArg toZMod hm
  simp [h0] at this

lemma reduce_x {x y : ℤ_[2]} (ha : toZMod A = 1) (hbc : toZMod B+toZMod C = 1)
    (he : curve A B C x y) : toZMod x = 0 := by
  unfold curve at he
  have hm := congrArg toZMod he
  simp only [map_add,map_mul,map_pow,map_sub,ha] at hm
  generalize toZMod x = i, toZMod y = j, toZMod B = b, toZMod C = c at *
  revert hm hbc
  clear * - i j b c
  revert i j b c
  decide

lemma reduce_num {x : ℤ_[2]} (hbc : toZMod B+toZMod C = 1) (hx : toZMod x = 0) :
    toZMod (num A B C x) = 1 := by
  unfold num
  simp only [map_add,map_sub,map_pow,map_ofNat,map_one,map_mul,hx]
  reduce_mod_char
  generalize toZMod B = b, toZMod C = c at *
  revert hbc
  clear * - b c
  revert b c
  decide

lemma small (ha : toZMod A = 1) (hbc : toZMod B+toZMod C = 1)
    (he : curve (A:ℚ_[2]) B C X Y)
    (hd : X' * den (A:ℚ_[2]) B C X = num (A:ℚ_[2]) B C X)
    (hx : ‖X‖ ≤ 1) : ‖X‖ < ‖X'‖ := by
  let x : ℤ_[2] := ⟨X,hx⟩
  let y : ℤ_[2] := ⟨Y,integral_y (x:=x) he⟩
  have h0 := reduce_x (x:=x) (y:=y) ha hbc (PadicInt.ext he)
  have hn := unit_norm (reduce_num (A:=A) hbc h0)
  have hd0 : toZMod (den A B C x) = 0 := by
    unfold den
    simp only [map_add,map_sub,map_pow,map_ofNat,map_one,map_mul,h0]
    reduce_mod_char
  have hh : ‖((den A B C x:ℤ_[2]):ℚ_[2])‖ < 1 :=
    (norm_lt_one_iff_dvd (den A B C x)).mpr (Quartic.kernel.mp hd0)
  have h' : X' * ((den A B C x:ℤ_[2]):ℚ_[2]) = ((num A B C x:ℤ_[2]):ℚ_[2]) := hd
  rw [← h',norm_mul] at hn
  apply lt_of_le_of_lt hx
  by_contra! h
  have := mul_le_mul_of_nonneg_right h (norm_nonneg ((den A B C x:ℤ_[2]):ℚ_[2]))
  linarith

lemma large (hd : X' * den (A:ℚ_[2]) B C X = num (A:ℚ_[2]) B C X)
    (hx : 1 < ‖X‖) : ‖X‖ < ‖X'‖ := by
  have hx0 : X ≠ 0 := norm_pos_iff.mp (by linarith)
  have ht : ‖X⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx
  let t : ℤ_[2] := ⟨X⁻¹,ht.le⟩
  have h0 := Quartic.kernel.mpr ((norm_lt_one_iff_dvd t).mp ht)
  let u := 1-2*B*t^2-8*C*t^3+(B^2-(1-4*A)*C)*t^4
  let v := 4+(1-4*A)*t+4*B*t^2+4*C*t^3
  have hu : toZMod u = 1 := by simp [u,h0]
  have hv : toZMod v = 0 := by
    simp only [v,map_add,map_sub,map_pow,map_ofNat,map_one,map_mul,h0]
    reduce_mod_char
  have hh : ‖(v:ℚ_[2])‖ < 1 := (norm_lt_one_iff_dvd v).mpr (Quartic.kernel.mp hv)
  have he : X' * (v:ℚ_[2]) = X*(u:ℚ_[2]) := by
    change X'*(4+(1-4*(A:ℚ_[2]))*X⁻¹+4*B*(X⁻¹)^2+4*C*(X⁻¹)^3) =
      X*(1-2*B*(X⁻¹)^2-8*C*(X⁻¹)^3+((B:ℚ_[2])^2-(1-4*(A:ℚ_[2]))*C)*(X⁻¹)^4)
    field_simp
    unfold den num at hd
    linear_combination hd
  have hn := congrArg (‖·‖) he
  rw [norm_mul,norm_mul,unit_norm hu,mul_one] at hn
  by_contra! h
  have e := mul_le_mul_of_nonneg_right h (norm_nonneg (v:ℚ_[2]))
  nlinarith

theorem grows (ha : toZMod A = 1) (hbc : toZMod B+toZMod C = 1)
    (he : curve (A:ℚ_[2]) B C X Y)
    (hd : X' * den (A:ℚ_[2]) B C X = num (A:ℚ_[2]) B C X) :
    ‖X‖ < ‖X'‖ :=
  (le_or_gt ‖X‖ 1).elim (small ha hbc he hd) (large hd)

end VisibilityTwins.Growth
