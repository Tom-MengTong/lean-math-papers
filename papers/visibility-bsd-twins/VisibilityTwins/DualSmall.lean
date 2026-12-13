module

public import VisibilityTwins.Dual

@[expose] public section

/-! The sign test at two and the common-exponent test at five. -/
namespace VisibilityTwins.Dual
open PadicInt

private noncomputable def four : ℤ_[2] →+* ZMod 4 := toZModPow 2

private lemma even {x : ℤ_[2]} (h : toZMod x = 0) : ∃ t, x = 2*t := by
  simpa [dvd_def] using Quartic.kernel.mp h

private lemma odd_four {x : ℤ_[2]} (hx : toZMod x ≠ 0) : four x = 1 ∨ four x = 3 := by
  have h : toZMod x = 1 := by
    generalize toZMod x = u at *
    fin_cases u <;> first | rfl | exact (hx rfl).elim
  obtain ⟨t,ht⟩ := even (show toZMod (x-1) = 0 by simp [h])
  rw [sub_eq_iff_eq_add.mp ht, map_add, map_mul, map_ofNat, map_one]
  generalize four t = u
  fin_cases u <;> decide

private lemma step_two {d w z k : ℤ_[2]} (hd : four d = 3)
    (h : d*w^2 = z^2-65*(4*k)^2) :
    (∃ W, w = 2*W) ∧ (∃ Z, z = 2*Z) := by
  have hr := congrArg four h
  simp only [map_mul,map_sub,map_pow,map_ofNat,hd] at hr
  reduce_mod_char at hr
  have e : ∀ a b : ZMod 4, 3*a^2 = b^2 → ¬(a = 1 ∨ a = 3) ∧ ¬(b = 1 ∨ b = 3) :=
    by decide
  obtain ⟨hw,hz⟩ := e _ _ hr
  exact ⟨even (by_contra fun hh => hw (odd_four hh)), even (by_contra fun hh => hz (odd_four hh))⟩

theorem at_two {d : ℤ} {R : ℕ} (hd : (d:ZMod 4) = 3) (hr : (R:ZMod 4) = 3) :
    ¬ Local 2 d R := by
  rintro ⟨m,n,w,hprim,h⟩
  let r := (R:ℤ_[2])*n^2
  let z := (d:ℤ_[2])*m^2 + 65*r
  have hh : four (d:ℤ_[2]) = 3 := by simpa only [map_intCast]
  have h₁ : (d:ℤ_[2])*w^2 = z^2 - 65*(4*(2*r))^2 := by
    unfold form at h
    unfold z r
    linear_combination h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := step_two hh h₁
  rw [hu,hv] at h₁
  have h₂ : (d:ℤ_[2])*u^2 = v^2-65*(4*r)^2 := by
    apply mul_left_cancel₀ (show (4:ℤ_[2]) ≠ 0 by norm_num)
    linear_combination h₁
  obtain ⟨_,⟨t,ht⟩⟩ := step_two hh h₂
  rw [ht] at hv
  have he := congrArg four hv
  unfold z r at he
  simp only [map_add,map_mul,map_pow,map_natCast,map_intCast,map_ofNat,hd,hr] at he
  have hp : (four m = 1 ∨ four m = 3) ∨ (four n = 1 ∨ four n = 3) :=
    hprim.imp odd_four odd_four
  reduce_mod_char at he
  rw [← mul_assoc (2:ZMod 4) 2] at he
  reduce_mod_char at he
  generalize four m = i, four n = j at he hp
  revert he hp
  clear * - i j
  revert i j
  decide

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private lemma five_dvd {x : ℤ_[5]} (h : toZMod x = 0) : ∃ y, x = 5*y := by
  simpa [dvd_def] using Quartic.kernel.mp h

theorem at_five_unit {d : ℤ} {R : ℕ} (hd : (d:ZMod 5) = 3) (hr : (R:ZMod 5) ≠ 0) :
    ¬ Local 5 d (5*R) := by
  rintro ⟨m,n,w,hprim,e⟩
  unfold form at e
  push_cast at e
  have h := congrArg toZMod e
  simp only [map_mul,map_pow,map_intCast,map_add,map_sub,map_ofNat,hd] at h
  reduce_mod_char at h
  have no3 : ∀ x y : ZMod 5, 3*x^2 = (3*y^2)^2 → y = 0 ∧ x = 0 := by decide
  obtain ⟨hm,hw⟩ := no3 _ _ h
  have hn := hprim.resolve_left (not_not.mpr hm)
  obtain ⟨k,hk⟩ := five_dvd hm
  obtain ⟨z,hz⟩ := five_dvd hw
  rw [hk,hz] at e
  have h₁ : (d:ℤ_[5])*z^2 =
      25*(d:ℤ_[5])^2*k^4 + 650*d*k^2*R*n^2 + 65*(R:ℤ_[5])^2*n^4 := by
    apply mul_left_cancel₀ (show (25:ℤ_[5]) ≠ 0 by norm_num)
    linear_combination e
  have h₂ := congrArg toZMod h₁
  simp only [map_mul,map_pow,map_intCast,map_add,map_ofNat,hd] at h₂
  reduce_mod_char at h₂
  have hz0 : toZMod z ^ 2 = 0 := (mul_eq_zero.mp h₂).resolve_left (by decide)
  obtain ⟨t,ht⟩ := five_dvd (by_contra fun hn => pow_ne_zero 2 hn hz0)
  rw [ht] at h₁
  have h₃ : 5*d*t^2 = 5*(d:ℤ_[5])^2*k^4 + 130*d*k^2*R*n^2 + 13*(R:ℤ_[5])^2*n^4 := by
    apply mul_left_cancel₀ (show (5:ℤ_[5]) ≠ 0 by norm_num)
    linear_combination h₁
  have e3 := congrArg toZMod h₃
  simp only [map_mul,map_pow,map_natCast,map_add,map_ofNat] at e3
  reduce_mod_char at e3
  exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hr)) (pow_ne_zero 4 hn) e3.symm

theorem at_five_ramified {a : ℤ} {R : ℕ} (ha : (a:ZMod 5) = 1) (hr : (R:ZMod 5) ≠ 0) :
    ¬ Local 5 (5*a) (5*R) := by
  intro h
  obtain ⟨m,n,z,hprim,e⟩ := reduce_both (p:=5) (a:=a) (by rw [ha]; decide) (by simpa using h)
  unfold form at e
  norm_num at e
  have h1 := congrArg toZMod e
  simp only [map_mul,map_pow,map_intCast,map_sub,map_add,map_ofNat,ha] at h1
  reduce_mod_char at h1
  have hm : toZMod m = 0 := by
    by_contra hn
    exact pow_ne_zero 2 (pow_ne_zero 2 hn) h1.symm
  have hn := hprim.resolve_left (not_not.mpr hm)
  obtain ⟨k,hk⟩ := five_dvd hm
  rw [hk] at e
  have h₂ : (a:ℤ_[5])*z^2 =
      125*(a:ℤ_[5])^2*k^4 + 650*a*k^2*R*n^2 + 13*(R*n^2)^2 := by
    apply mul_left_cancel₀ (show (5:ℤ_[5]) ≠ 0 by norm_num)
    linear_combination e
  have h₃ := congrArg toZMod h₂
  simp only [map_mul,map_pow,map_intCast,map_natCast,map_add,map_ofNat,ha] at h₃
  reduce_mod_char at h₃
  have no3 : ∀ x y : ZMod 5, y ≠ 0 → x^2 ≠ 3*y^2 := by decide
  exact no3 _ _ (mul_ne_zero hr (pow_ne_zero 2 hn)) h₃

end VisibilityTwins.Dual
