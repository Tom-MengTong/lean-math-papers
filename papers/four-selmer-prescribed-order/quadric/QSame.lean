import QSingular
import QBoth
import QSignal
/-! Independence of all compatible classes, frequency by frequency
in a, even when the two moduli overlap. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {G : Rect} {R : ℕ}
private def Invariant (l : ℕ) : Prop := ∀ (_ : NeZero l) (G : Rect) (R : ℕ),
  G.reg R → ∀ (x y : Pt), fits G R x → fits G R y → ∀ a : (ZMod l)ˣ,
    localFactor G R a x = localFactor G R a y

private lemma power_invariant (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : Invariant (p^k) := by
  by_cases he : k = 1
  · rw [he,pow_one]
    intro _ G R _ x y hx hy a
    by_cases hd : p ∣ R
    · rw [fixed_local hd a hx,fixed_local hd a hy]
    exact coprime_local (hp.coprime_iff_not_dvd.mpr hd).symm _
  intro _ G R hr x y hx hy a
  by_cases hd : p ∣ R
  · have ht : p^2 ∣ p^k := pow_dvd_pow p (by omega)
    rw [repeated_local hr hp hd ht a hx,repeated_local hr hp hd ht a hy]
  exact coprime_local ((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right _) _

private lemma product_invariant (m n : ℕ) (hm : 1 < m) (hn : 1 < n) (hc : m.Coprime n)
    (ih : Invariant m) (jh : Invariant n) : Invariant (m*n) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  intro _ G R hr x y hx hy a
  rw [local_crt hc,local_crt hc G R a y,ih inferInstance G R hr x y hx hy,
    jh inferInstance G R hr x y hx hy]

theorem local_same {l : ℕ} [NeZero l] (hr : G.reg R) {x y : Pt}
    (hx : fits G R x) (hy : fits G R y) (a : (ZMod l)ˣ) :
    localFactor G R a x = localFactor G R a y := by
  have h0 : Invariant 0 := by intro h; exact False.elim (h.out rfl)
  have h1 : Invariant 1 := by
    intro _ H T _ v w _ _ d
    exact coprime_local (Nat.coprime_one_right _) d
  exact Nat.recOnPosPrimePosCoprime (motive:=Invariant) power_invariant h0 h1 product_invariant
    l inferInstance G R hr x y hx hy a

theorem zero_same {l : ℕ} [NeZero l] [NeZero R] (hr : G.reg R) {s t : Vec4 R}
    (hs : G.good s) (ht : G.good t) (a : (ZMod l)ˣ) (β : ℝ) :
    (∑ v, ∑ c, atZero G a s v c β) = ∑ v, ∑ c, atZero G a t v c β := by
  rw [flat,flat,local_same hr (fits_of_good hs) (fits_of_good ht)]

#print axioms zero_same
end
end FourSelmer.Arc.Expand
