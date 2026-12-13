module

public import VisibilityTwins.Support
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! A two-adic obstruction for even squarefree representatives. -/

namespace VisibilityTwins.Quartic

open PadicInt

private lemma even {x : ℤ_[2]} (h : toZMod x = 0) : ∃ t, x = 2*t := by
  change (2 : ℤ_[2]) ∣ x
  simpa using kernel.mp h

private noncomputable def four : ℤ_[2] →+* ZMod 4 := toZModPow 2

private lemma oddFour {x : ℤ_[2]} (hx : toZMod x ≠ 0) :
    four x = 1 ∨ four x = 3 := by
  have h : toZMod x = 1 := by
    generalize toZMod x = u at *
    fin_cases u <;> first | rfl | exact (hx rfl).elim
  obtain ⟨t,ht⟩ := even (show toZMod (x-1) = 0 by simp [h])
  rw [sub_eq_iff_eq_add.mp ht, map_add, map_mul, map_ofNat, map_one]
  generalize four t = u
  fin_cases u <;> decide

private lemma firstFour :
    ∀ a k z : ZMod 4, a = 1 ∨ a = 3 →
      a*z^2 = 2*a^2*k^4 - 65*a*k^2*3 + 520*3^2 → k^2 = 0 := by
  decide

private lemma lastFour :
    ∀ a k z : ZMod 4, a = 1 ∨ a = 3 →
      a*z^2 ≠ 8*a^2*k^4 - 65*a*k^2*3 + 130*3^2 := by
  decide

private lemma liftEvenSq {x : ℤ_[2]} (h : (four x)^2 = 0) : ∃ t, x = 2*t := by
  apply even
  by_contra hn
  rcases oddFour hn with e|e <;> rw [e] at h <;> revert h <;> decide

private lemma firstStep {a m r z : ℤ_[2]} (ha : toZMod a ≠ 0)
    (he : 2*a*z^2 = (a*m^2-65*r)^2-65*r^2) :
    ∃ k t : ℤ_[2], m = 2*k ∧ a*t^2 = 2*a^2*k^4 - 65*a*k^2*r + 520*r^2 := by
  have hm : toZMod m = 0 := by
    have h := congrArg toZMod he
    simp only [map_sub, map_pow, map_mul, map_ofNat] at h
    reduce_mod_char at h
    have h1 : (toZMod a * (toZMod m)^2)^2 = 0 := by
      linear_combination (norm := (ring_nf; reduce_mod_char)) -h
    by_contra h0
    exact pow_ne_zero 2 (mul_ne_zero ha (pow_ne_zero 2 h0)) h1
  obtain ⟨k,hk⟩ := even hm
  rw [hk] at he
  have hz : toZMod z = 0 := by
    have h1 : a*z^2 = 4*(2*a^2*k^4 - 65*a*k^2*r + 520*r^2) := by
      apply mul_left_cancel₀ (show (2:ℤ_[2]) ≠ 0 by norm_num)
      linear_combination he
    have h := congrArg toZMod h1
    simp only [map_sub, map_pow, map_add, map_mul, map_ofNat] at h
    reduce_mod_char at h
    simpa [ha] using h
  obtain ⟨t,ht⟩ := even hz
  rw [ht] at he
  refine ⟨k,t,hk,?_⟩
  apply mul_left_cancel₀ (show (8:ℤ_[2]) ≠ 0 by norm_num)
  linear_combination he

/-- If R/2 is 3 modulo 4, no class of valuation one at 2 is locally soluble. -/
theorem atTwo {a R : ℕ} (ha : (a : ZMod 2) ≠ 0) (hr : R % 4 = 3) :
    ¬ Local 2 (2*a : ℕ) (2*R : ℕ) := by
  intro h
  obtain ⟨m,n,z,hprim,he⟩ := reduce_both ha h
  have ha' : toZMod (a : ℤ_[2]) ≠ 0 := by simpa
  let r : ℤ_[2] := R*n^2
  obtain ⟨k,t,hk,ht⟩ := firstStep (a:=(a:ℤ_[2])) (m:=m) (z:=z) (r:=r) ha'
    (by unfold form at he; unfold r; norm_num at he; linear_combination he)
  have hn : toZMod n ≠ 0 := by
    apply hprim.resolve_left
    rw [hk, map_mul, map_ofNat]
    reduce_mod_char; simp
  have hr' : four r = 3 := by
    have hR : (R:ZMod 4) = 3 := by rw [← ZMod.natCast_mod, hr]; decide
    unfold r
    rw [map_mul, map_pow, map_natCast, hR]
    rcases oddFour hn with e|e <;> rw [e] <;> decide
  have t0 := congrArg four ht
  simp only [map_pow, map_mul, map_add, map_sub, map_ofNat, hr'] at t0
  obtain ⟨j,hj⟩ := liftEvenSq (firstFour _ _ _ (oddFour ha') t0)
  rw [hj] at ht
  have ht0 : toZMod t = 0 := by
    have e := congrArg toZMod ht
    simp only [map_pow, map_mul, map_add, map_sub, map_ofNat] at e
    reduce_mod_char at e
    simpa [ha] using e
  obtain ⟨w,hw⟩ := even ht0
  rw [hw] at ht
  have e : (a:ℤ_[2])*w^2 = 8*(a:ℤ_[2])^2*j^4-65*(a:ℤ_[2])*j^2*r+130*r^2 := by
    apply mul_left_cancel₀ (show (4:ℤ_[2]) ≠ 0 by norm_num)
    linear_combination ht
  have ee := congrArg four e
  simp only [map_pow, map_mul, map_add, map_sub, map_ofNat, hr'] at ee
  exact lastFour _ _ _ (oddFour ha') ee

end VisibilityTwins.Quartic
