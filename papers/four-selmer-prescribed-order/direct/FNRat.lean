import FNGood
import FNCode
import FNNorm

/-! Odd valuation support is finite, even with collisions between
the twisting product and the two moving arguments. -/
namespace FourSelmer.Local
open FourSelmer.Place.Cover
variable {U V a b c : ℚ}

lemma parity (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hsq : IsSquare (a*b*c))
    (hu : U ≠ 0) (hv : V ≠ 0) (hs : U+V ≠ 0) (p : ℕ) [hp : Fact p.Prime]
    (s : Sol (U:ℚ_[p]) V a b c) :
    (padicValRat p U = 0 → padicValRat p V = 0 → padicValRat p a % 2 = 0) ∧
    (padicValRat p U = 0 → padicValRat p (U+V) = 0 → padicValRat p b % 2 = 0) ∧
    (padicValRat p V = 0 → padicValRat p (U+V) = 0 → padicValRat p c % 2 = 0) := by
  have e := (Rat.isSquare_iff_even_factorization.mp hsq).2 p hp.out
  rw [padicValRat.mul (mul_ne_zero ha hb) hc,padicValRat.mul ha hb,Int.even_iff] at e
  have g := good s (Rat.cast_ne_zero.mpr ha) (Rat.cast_ne_zero.mpr hb)
    (Rat.cast_ne_zero.mpr hc) (Rat.cast_ne_zero.mpr hu) (Rat.cast_ne_zero.mpr hv)
    (by rw [←Rat.cast_add]; exact Rat.cast_ne_zero.mpr hs)
    (by simpa only [Padic.valuation_ratCast] using e)
  simpa only [←Rat.cast_add,Padic.valuation_ratCast] using g

lemma support (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hsq : IsSquare (a*b*c))
    (hu : U ≠ 0) (hv : V ≠ 0) (hs : U+V ≠ 0)
    (sol : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Sol (U:ℚ_[p]) V a b c)) :
    Small (bad U V) a ∧ Small (bad U V) b ∧ Small (bad U V) c := by
  have g (p : ℕ) (hp : p.Prime) (h : p ∉ bad U V) :
      padicValRat p a % 2 = 0 ∧ padicValRat p b % 2 = 0 ∧ padicValRat p c % 2 = 0 := by
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨s⟩ := sol p
    obtain ⟨A,B,C⟩ := parity ha hb hc hsq hu hv hs p s
    simp only [bad,Finset.mem_union,not_or] at h
    have i := outside_primes hp hu h.1.1
    have j := outside_primes hp hv h.1.2
    have k := outside_primes hp hs h.2
    exact ⟨A i j,B i k,C j k⟩
  exact ⟨⟨ha,fun p hp h => (g p hp h).1⟩,⟨hb,fun p hp h => (g p hp h).2.1⟩,
    ⟨hc,fun p hp h => (g p hp h).2.2⟩⟩

#print axioms support
end FourSelmer.Local
