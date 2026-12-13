module

public import VisibilityTwins.Kummer

@[expose] public section

/-! Independent descent in the reverse direction. The signed representatives
need care here: C(a,b) has a real component with negative x-coordinates. -/
namespace VisibilityTwins.Dual
open PadicInt

def form {K : Type*} [CommRing K] (d R m n : K) :=
  (d*m^2+65*R*n^2)^2-65*(8*R*n^2)^2

def Local (p : ℕ) [Fact p.Prime] (d : ℤ) (R : ℕ) :=
  ∃ m n w : ℤ_[p], (toZMod m ≠ 0 ∨ toZMod n ≠ 0) ∧
    (d:ℤ_[p])*w^2 = form (d:ℤ_[p]) R m n

variable {p : ℕ} [Fact p.Prime] {d : ℤ} {R : ℕ}

lemma normalize (hd : Squarefree d)
    (h : Kummer.Cover (130*(R:ℚ_[p])) (65*(R:ℚ_[p])^2) (d:ℚ_[p])) :
    Local p d R := by
  obtain ⟨m,n,w,hn,he⟩ := h
  have hnd : ¬ (p:ℤ)^2 ∣ d := by
    rw [← Nat.cast_pow,Int.natCast_dvd,sq]
    exact Nat.squarefree_iff_prime_squarefree.mp (Int.squarefree_natAbs.mpr hd) p Fact.out
  apply Quartic.normalize_binary (m:=m) (n:=n) (w:=w) (form (d:ℤ_[p]) R) hnd hn
  intro t a b ha hb
  unfold form
  push_cast
  rw [ha,hb,show ((65:ℤ_[p]):ℚ_[p]) = 65 from rfl,show ((8:ℤ_[p]):ℚ_[p]) = 8 from rfl]
  linear_combination t^4*he

lemma cofactor {a : ℤ} (hd : Squarefree d) (e : d = p*a) : (a:ZMod p) ≠ 0 := by
  intro hz
  have ha : (p:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz
  apply Nat.squarefree_iff_prime_squarefree.mp (Int.squarefree_natAbs.mpr hd) p Fact.out
  rw [← Int.natCast_dvd, Nat.cast_mul, e]
  exact mul_dvd_mul (dvd_refl _) ha

lemma divide_once {a m w r : ℤ_[p]} (ha : toZMod a ≠ 0)
    (e : p*a*w^2 = ((p:ℤ_[p])*a*m^2 + 65*(p*r))^2 - 65*(8*(p*r))^2) :
    ∃ t : ℤ_[p], p*a*t^2 = (a*m^2 + 65*r)^2 - 65*(8*r)^2 := by
  have hn : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : a*w^2 = p*((a*m^2 + 65*r)^2 - 65*(8*r)^2) := by
    apply mul_left_cancel₀ hn
    linear_combination e
  have hw : toZMod w = 0 := by
    have h := congrArg toZMod h1
    simp [ha] at h
    exact h
  obtain ⟨t,ht⟩ := Quartic.kernel.mp hw
  refine ⟨t,?_⟩
  apply mul_left_cancel₀ hn
  rw [ht] at h1
  linear_combination h1

lemma support {a : ℤ} (ha : (a : ZMod p) ≠ 0)
    (h : Local p (p*a) R) (h65 : (65:ZMod p) = 0 → p ∣ R) : p ∣ R := by
  by_contra hn
  have h0 := mt h65 hn
  have hR : (R:ZMod p) ≠ 0 := mt (Quartic.red_dvd R).mp hn
  obtain ⟨m,n,w,hprim,e⟩ := h
  unfold form at e
  push_cast at e
  have hn0 : toZMod n = 0 := by
    have h := congrArg toZMod e
    simp only [map_mul,map_pow,map_add,map_sub,map_natCast,map_intCast,ZMod.natCast_self,
      zero_mul,map_ofNat] at h
    have he : (65:ZMod p)*R^2*toZMod n^4 = 0 := by linear_combination -h
    by_contra hh
    exact mul_ne_zero (mul_ne_zero h0 (pow_ne_zero 2 hR)) (pow_ne_zero 4 hh) he
  have hm := hprim.resolve_right (not_not.mpr hn0)
  obtain ⟨k,hk⟩ := Quartic.kernel.mp hn0
  rw [hk] at e
  obtain ⟨t,ht⟩ := divide_once (a:=(a:ℤ_[p])) (m:=m) (w:=w) (r:=R*p*k^2)
    (by simpa using ha) (by linear_combination e)
  have h := congrArg toZMod ht
  simp at h
  exact pow_ne_zero 2 (mul_ne_zero ha (pow_ne_zero 2 hm)) h.symm

lemma reduce_both {a : ℤ} (ha : (a:ZMod p) ≠ 0) (h : Local p (p*a) (p*R)) :
    ∃ m n t : ℤ_[p], (toZMod m ≠ 0 ∨ toZMod n ≠ 0) ∧
      p*(a:ℤ_[p])*t^2 = form (a:ℤ_[p]) R m n := by
  obtain ⟨m,n,w,hprim,e⟩ := h
  unfold form at e
  push_cast at e
  obtain ⟨t,ht⟩ := divide_once (a:=(a:ℤ_[p])) (m:=m) (w:=w) (r:=R*n^2)
    (by simpa using ha) (by linear_combination e)
  refine ⟨m,n,t,hprim,?_⟩
  unfold form
  linear_combination ht

lemma root_of_reduction {a : ℤ} (ha : (a:ZMod p) ≠ 0)
    (hR : (R:ZMod p) ≠ 0) (h8 : (8:ZMod p) ≠ 0) (h : Local p (p*a) (p*R)) :
    ∃ s m : ZMod p, s^2 = 65 ∧ (a:ZMod p)*m^2 = R*(-65+8*s) := by
  obtain ⟨m,n,t,hprim,e⟩ := reduce_both ha h
  unfold form at e
  have hr := congrArg toZMod e
  simp only [map_mul,map_pow,map_add,map_sub,map_natCast,map_intCast,ZMod.natCast_self,
      zero_mul,map_ofNat] at hr
  have hn : toZMod n ≠ 0 := by
    intro hn
    have hm := hprim.resolve_right (not_not.mpr hn)
    simp [hn] at hr
    exact pow_ne_zero 2 (mul_ne_zero ha (pow_ne_zero 2 hm)) hr.symm
  refine ⟨(a*toZMod m^2+65*R*toZMod n^2)/(8*R*toZMod n^2),toZMod m/toZMod n,?_,?_⟩
  · field_simp
    linear_combination -hr
  · field_simp
    ring

end VisibilityTwins.Dual
