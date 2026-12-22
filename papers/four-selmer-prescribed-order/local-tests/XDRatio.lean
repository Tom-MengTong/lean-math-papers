import XDSupport
import LCLink

/-! Change representatives in a local square test. -/
open Finset
noncomputable section
namespace FourSelmer.Local
variable {p N D L K q j : ℕ} {U V a b : ℚ}

lemma sq_change {F : Type*} [Field F] {x y z : F} (hy : y ≠ 0) (hz : z ≠ 0)
    (e : IsSquare (y*z)) : IsSquare (x*y) ↔ IsSquare (x*z) :=
  ⟨fun s => sq_link hy s e,fun s => sq_join hz s e⟩

lemma nat_symbol [Fact q.Prime] (hq : q ≠ 2) (hn : ¬ q ∣ j) :
    IsSquare (j:ℚ_[q]) ↔ jacobiSym (j:ℤ) q = 1 := by
  have he : ¬ (q:ℤ) ∣ j := by exact_mod_cast hn
  rw [←Int.cast_natCast,TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one hq he,
    jacobiSym.legendreSym.to_jacobiSym]

lemma on_factor (hj : j ≠ 0) {t : ℕ} (hd : j ∣ t) : On t (j:ℚ) :=
  ⟨Nat.cast_ne_zero.mpr hj,fun r _ e =>
    by rw [val_zero (.inl rfl) (fun v => e (v.trans hd))];rfl⟩

namespace SplitRow
variable (g : SplitRow p N D L K U V) [Fact q.Prime] (e : q ∈ D.primeFactors)
include g e

lemma minus : IsSquare (-1:ℚ_[q]) := Family.Residue.split_minus (g.pool q e)

lemma old_sq (h : On (2*L*K) a) : IsSquare (a:ℚ_[q]) :=
  h.split g.ne_outer q (g.minus e) (g.common q e)

lemma old_factor (h : j ∣ 2*L*K) : IsSquare (j:ℚ_[q]) := by
  simpa only [Rat.cast_natCast] using g.old_sq e (on_factor (ne_zero_of_dvd_ne_zero g.ne_outer h) h)

lemma old_two : IsSquare (2:ℚ_[q]) := by
  simpa only [Nat.cast_ofNat] using g.old_factor e (j:=2) (by simp [mul_assoc])

lemma signed_factor {z : ℕ} (h : a = z ∨ a = -(z:ℚ)) :
    IsSquare ((a:ℚ_[q])*(z:ℚ_[q])) := by
  rcases h with rfl|rfl
  · rw [Rat.cast_natCast,←sq];exact .sq _
  simpa only [Rat.cast_neg,Rat.cast_natCast,neg_mul,one_mul,sq] using
    (g.minus e).mul (.sq (z:ℚ_[q]))

lemma u_test : IsSquare ((U:ℚ_[q])*((D:ℚ_[q])*p)) := by
  rw [g.left]
  push_cast
  have hl := g.old_factor e (j:=L) ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  convert ((g.old_two e).mul hl).mul (.sq ((D:ℚ_[q])*p)) using 1
  ring

lemma v_test : IsSquare ((V:ℚ_[q])*((D:ℚ_[q])*N)) := by
  have t := g.signed_factor e g.right
  have h : (D:ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr g.sf.ne_zero
  have n : (N:ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr g.free.ne_zero
  push_cast at t
  refine sq_link (mul_ne_zero (mul_ne_zero (by norm_num) h) n) t ?_
  convert (g.old_two e).mul (.sq ((D:ℚ_[q])*N)) using 1
  ring

lemma w_test : IsSquare (((U:ℚ_[q])+V)*D) := by
  have t := g.signed_factor e g.outer
  have h : (D:ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr g.sf.ne_zero
  have k : (K:ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr g.shift
  push_cast at t
  refine sq_link (mul_ne_zero (mul_ne_zero (by norm_num) h) k) t ?_
  convert ((g.old_two e).mul (g.old_factor e (dvd_mul_left K (2*L)))).mul
    (.sq (D:ℚ_[q])) using 1
  ring

#print axioms u_test
#print axioms v_test
#print axioms w_test
end SplitRow
end FourSelmer.Local
