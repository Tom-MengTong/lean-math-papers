module

public import VisibilityTwins.Quartic
public import VisibilityTwins.Primes

@[expose] public section

/-! Necessary local conditions. At a prime dividing d once, reduction of
the scaled equation forces 65 to be a square unless it vanishes. -/

namespace VisibilityTwins
namespace Quartic

open PadicInt
variable {p : ℕ} [Fact p.Prime]

lemma red_dvd (x : ℕ) : (x : ZMod p) = 0 ↔ p ∣ x := ZMod.natCast_eq_zero_iff x p

lemma cofactor {d d' : ℕ} (hd : Squarefree d) (e : d = p*d') : (d' : ZMod p) ≠ 0 := by
  rw [Ne, red_dvd]
  intro h
  apply Nat.squarefree_iff_prime_squarefree.mp hd p Fact.out
  rw [e]
  exact mul_dvd_mul (dvd_refl _) h

/-- Remove one factor p from each of d and R*n² and prove that p divides w. -/
lemma divide_once {a m w r : ℤ_[p]} (ha : toZMod a ≠ 0)
    (e : p*a*w^2 = ((p:ℤ_[p])*a*m^2 - 65*(p*r))^2 - 65*(p*r)^2) :
    ∃ z : ℤ_[p], p*a*z^2 = (a*m^2 - 65*r)^2 - 65*r^2 := by
  have hn : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e1 : a*w^2 = p*((a*m^2 - 65*r)^2 - 65*r^2) := by
    apply mul_left_cancel₀ hn
    linear_combination e
  have hw : toZMod w = 0 := by
    have h := congrArg toZMod e1
    simp [ha] at h
    exact h
  obtain ⟨z,hz⟩ := kernel.mp hw
  refine ⟨z, ?_⟩
  apply mul_left_cancel₀ hn
  rw [hz] at e1
  linear_combination e1

lemma reduce_both {a R : ℕ} (ha : (a : ZMod p) ≠ 0)
    (h : Local p (p*a : ℕ) (p*R : ℕ)) :
    ∃ m n z : ℤ_[p], (toZMod m ≠ 0 ∨ toZMod n ≠ 0) ∧
      p*(a:ℤ_[p])*z^2 = form (a:ℤ_[p]) R m n := by
  obtain ⟨m,n,w,hprim,e⟩ := h
  unfold form at e
  push_cast at e
  obtain ⟨z,hz⟩ := divide_once (a := (a:ℤ_[p])) (m:=m) (w:=w) (r := R*n^2)
    (by simpa using ha) (by linear_combination e)
  refine ⟨m,n,z,hprim,?_⟩
  unfold form
  linear_combination hz

/-- Away from the coefficient primes and R no new prime can enter d. -/
lemma support {a R : ℕ} (ha : (a : ZMod p) ≠ 0)
    (h : Local p (p*a : ℕ) R) (h4160 : (4160 : ZMod p) = 0 → p ∣ R) : p ∣ R := by
  by_contra hn
  have h0 := mt h4160 hn
  have hR : (R : ZMod p) ≠ 0 := mt (red_dvd R).mp hn
  obtain ⟨m,n,w,hprim,e⟩ := h
  unfold form at e
  push_cast at e
  have hn0 : toZMod n = 0 := by
    have h := congrArg toZMod e
    simp only [map_mul, map_pow, map_sub, map_natCast, ZMod.natCast_self, zero_mul,
      map_ofNat] at h
    have he : (4160:ZMod p)*R^2*toZMod n^4 = 0 := by linear_combination -h
    by_contra hh
    exact mul_ne_zero (mul_ne_zero h0 (pow_ne_zero 2 hR)) (pow_ne_zero 4 hh) he
  have hm := hprim.resolve_right (not_not.mpr hn0)
  obtain ⟨k, hk⟩ := kernel.mp hn0
  rw [hk] at e
  obtain ⟨z,hz⟩ := divide_once (a := (a:ℤ_[p])) (m:=m) (w:=w) (r := R*p*k^2)
    (by simpa using ha) (by linear_combination e)
  have h := congrArg toZMod hz
  simp at h
  exact pow_ne_zero 2 (mul_ne_zero ha (pow_ne_zero 2 hm)) h.symm

lemma root_of_reduction {a R : ℕ} (ha : (a : ZMod p) ≠ 0)
    (hR : (R : ZMod p) ≠ 0) (h : Local p (p*a : ℕ) (p*R : ℕ)) :
    ∃ s m : ZMod p, s^2 = 65 ∧ (a:ZMod p)*m^2 = R*(65+s) := by
  obtain ⟨m,n,z,hprim,hz⟩ := reduce_both ha h
  unfold form at hz
  have he := congrArg toZMod hz
  simp only [map_mul, map_pow, map_sub, map_natCast, ZMod.natCast_self, zero_mul,
    map_ofNat] at he
  have hn : toZMod n ≠ 0 := by
    intro hn
    have hm := hprim.resolve_right (not_not.mpr hn)
    simp [hn] at he
    exact pow_ne_zero 2 (mul_ne_zero ha (pow_ne_zero 2 hm)) he.symm
  refine ⟨(a*toZMod m^2 - 65*R*toZMod n^2)/(R*toZMod n^2),toZMod m/toZMod n,?_,?_⟩
  · rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero hR (pow_ne_zero 2 hn)))]
    linear_combination -he
  · field_simp
    ring

end Quartic
end VisibilityTwins
