module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The quartic obstruction via periods of order 5 and 13.
No class field theory or Dirichlet character conductor calculation is assumed. -/

namespace VisibilityTwins
namespace Periods

variable {K : Type*} [Field K]

def X (z : K) : K := 1 + 2*(z + z^4)
def B (z : K) : K := z - z^4
def Y (t : K) : K := 1 + 2*(t + t^3 + t^4 + t^9 + t^10 + t^12)
def C (t : K) : K := t + t^3 + t^9 - t^4 - t^10 - t^12

lemma five {z : K} (hz : IsPrimitiveRoot z 5) :
    X z ^ 2 = 5 ∧ 2 * B z ^ 2 = -(5 + X z) := by
  have hn := sub_ne_zero.mpr (hz.ne_one (by decide))
  constructor
  · apply mul_left_cancel₀ hn
    unfold X
    linear_combination (4*z^4 - 4*z^3 + 8*z - 4) * hz.pow_eq_one
  · apply mul_left_cancel₀ hn
    unfold X B
    linear_combination (2*z^4 - 2*z^3 - 4*z + 6) * hz.pow_eq_one

lemma thirteen {t : K} (ht : IsPrimitiveRoot t 13) :
    Y t ^ 2 = 13 ∧ 2 * C t ^ 2 = 3 * Y t - 13 := by
  have hn := sub_ne_zero.mpr (ht.ne_one (by decide))
  constructor
  · apply mul_left_cancel₀ hn
    unfold Y
    linear_combination (4*t^12 - 4*t^11 + 8*t^10 - 4*t^8 + 4*t^7 -
      4*t^6 - 4*t^5 + 8*t^4 + 16*t - 12) * ht.pow_eq_one
  · apply mul_left_cancel₀ hn
    unfold Y C
    linear_combination (2*t^12 - 2*t^11 + 4*t^10 - 8*t^9 + 6*t^8 - 6*t^7 +
      6*t^6 - 2*t^5 + 4*t^4 - 8*t^3 + 8*t^2 - 16*t + 10) * ht.pow_eq_one

/-- A product of two periods is a square root up to the indicated scalar. -/
lemma period_sq {x y b c : K} (h2 : (2:K) ≠ 0) (hx : x^2 = 5) (hy : y^2 = 13)
    (hb : 2*b^2 = -(5+x)) (hc : 2*c^2 = 3*y-13) :
    (b*c*(4-x+y))^2 = 2*(65-x*y) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 h2)
  linear_combination
    2*c^2*(4-x+y)^2 * hb - (5+x)*(4-x+y)^2 * hc +
    (-3*x*y+13*x+6*y^2-17*y-39) * hx + (-3*x*y+19*x-15*y-25) * hy

variable {q : ℕ} [Fact q.Prime] [CharP K q]

lemma frob_powers {t : K} (ht : IsPrimitiveRoot t 13) (h13 : q % 13 = 10)
    (n : ℕ) : frobenius K q (t ^ n) = t ^ ((n * 10) % 13) := by
  rw [frobenius_def, ← pow_mul, ← pow_mod_orderOf t (n*q), ← ht.eq_orderOf,
    Nat.mul_mod n q, h13, ← Nat.mul_mod_mod, Nat.mod_mul_mod]

lemma frob_thirteen {t : K} (ht : IsPrimitiveRoot t 13) (h13 : q % 13 = 10) :
    frobenius K q (Y t) = Y t ∧ frobenius K q (C t) = -C t := by
  have ht1 : frobenius K q t = t^10 := by simpa using frob_powers ht h13 1
  unfold Y C
  simp only [map_add, map_mul, map_one, map_sub, map_ofNat, frob_powers ht h13, ht1]
  norm_num only
  constructor <;> ring

lemma frob_five {z : K} (hz : IsPrimitiveRoot z 5) (h5 : q % 5 = 1) :
    frobenius K q (X z) = X z ∧ frobenius K q (B z) = B z := by
  have hz1 : frobenius K q z = z := by
    rw [frobenius_def, ← pow_mod_orderOf, ← hz.eq_orderOf, h5, pow_one]
  simp only [X, B, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hz1, and_self]


lemma fixed {K : Type*} [Field K] [Algebra (ZMod q) K] [CharP K q] (r : ZMod q) :
    frobenius K q (algebraMap (ZMod q) K r) = algebraMap (ZMod q) K r := by
  rw [frobenius_def, ← map_pow, ZMod.pow_card]

lemma anti_fixed {r w : K} (h2 : (2 : K) ≠ 0)
    (hr : frobenius K q r = -r) (hw : frobenius K q w = w) (hn : w ≠ 0)
    (he : r^2 = w^2) : False := by
  have h : frobenius K q r = r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
    · rw [e, hw]
    · rw [e, map_neg, hw]
  have hr0 : r = 0 := (mul_eq_zero.mp (show 2*r = 0 by
    linear_combination hr - h)).resolve_left h2
  exact pow_ne_zero 2 hn (by rw [← he, hr0]; simp)

omit [Fact q.Prime] in
lemma small {n : ℕ} (hn : 0 < n) (hl : n < q) : (n : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K q]
  exact Nat.not_dvd_of_pos_of_lt hn hl

lemma sqrt_three (h24 : q % 24 = 1) : IsSquare (3 : ZMod q) := by
  have h3 : q % 3 = 1 := by omega
  have h4 : q % 4 = 1 := by omega
  have he : IsSquare (q : ZMod 3) := by
    rw [← ZMod.natCast_mod, h3, Nat.cast_one]
    exact ⟨1, by simp⟩
  have h := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4
    (show 3 ≠ (2:ℕ) by decide)).mpr he
  norm_num at h
  exact h

/-- The primitive-root construction detects both choices of the square root of 65. -/
theorem gamma_nonsquare (hq : 3120 < q) (h24 : q % 24 = 1) (h5 : q % 5 = 1)
    (h13 : q % 13 = 10) (s : ZMod q) (hs : s^2 = 65) :
    ¬ IsSquare (25350 + 390 * s) := by
  let L := AlgebraicClosure (ZMod q)
  let ι := algebraMap (ZMod q) L
  have : NeZero ((5 : ℕ) : ZMod q) := ⟨small (by decide) (by omega : 5 < q)⟩
  have : NeZero ((13 : ℕ) : ZMod q) := ⟨small (by decide) (by omega : 13 < q)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L 5
  obtain ⟨t,ht⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L 13
  obtain ⟨hx,hb⟩ := five hz
  obtain ⟨hy,hc⟩ := thirteen ht
  obtain ⟨fx,fb⟩ := frob_five hz h5
  obtain ⟨fy,fc⟩ := frob_thirteen ht h13
  obtain ⟨u,hu⟩ := (sqrt_three h24).exists_sq
  have hu' : (ι u)^2 = 3 := by rw [← map_pow, ← hu, map_ofNat]
  have h2 : (2:L) ≠ 0 := by
    simpa using (small (K := L) (by decide) (by omega : 2 < q))
  have h65 : (65:L) ≠ 0 := by
    simpa using (small (K := L) (by decide) (by omega : 65 < q))
  have hn : (3120:L) ≠ 0 := by simpa using (small (K := L) (by decide) hq)
  let S := X z * Y t
  have hS : S^2 = 65 := by unfold S; rw [mul_pow, hx, hy]; norm_num
  have fS : frobenius L q S = S := by unfold S; rw [map_mul, fx, fy]
  let a := ι u * S * (B z*C t*(4-X z+Y t))
  have ha : a^2 = 25350 - 390*S := by
    unfold a
    rw [mul_pow, mul_pow, hu', hS, period_sq h2 hx hy hb hc]
    unfold S
    ring
  have fa : frobenius L q a = -a := by
    unfold a ι
    simp only [map_mul, map_add, map_sub, map_ofNat, fixed, fS, fx, fy, fb, fc]
    ring
  have nn : 3120*S ≠ 0 := mul_ne_zero hn (fun e => h65 (by rw [← hS,e]; simp))
  have hnorm : (25350 + 390*S)*(25350 - 390*S) = (3120*S)^2 := by
    linear_combination -9886500 * hS
  intro h
  obtain ⟨w,hw⟩ := h.exists_sq
  have hw' : (ι w)^2 = 25350 + 390*ι s := by
    rw [← map_pow, ← hw, map_add, map_mul, map_ofNat, map_ofNat]
  have he : (ι s)^2 = S^2 := by rw [← map_pow, hs, map_ofNat, hS]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
  · apply anti_fixed (q := q) (r := ι w*a) h2 _ _ nn
    · rw [mul_pow, hw', e, ha, hnorm]
    · rw [map_mul, fa, show frobenius L q (ι w) = ι w from fixed w, mul_neg]
    · rw [map_mul, map_ofNat, fS]
  · rw [e, mul_neg, ← sub_eq_add_neg] at hw'
    have hn' : ι w ≠ 0 := by
      intro ew
      apply pow_ne_zero 2 nn
      rw [← hnorm, ← hw', ew]
      simp
    exact anti_fixed h2 fa (fixed w) hn' (ha.trans hw'.symm)

end Periods
end VisibilityTwins
