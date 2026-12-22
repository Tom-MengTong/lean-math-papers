import XDRatio

/-! Stripping a local uniformizer at q agrees with stripping the
entire block of twisting primes over the rationals. -/
open Finset
noncomputable section
namespace FourSelmer.Local.SplitRow
variable {p N D L K q : ℕ} {U V a b c : ℚ} {T : Finset ℕ}
    (g : SplitRow p N D L K U V) [Fact q.Prime] (e : q ∈ D.primeFactors)
include g e

lemma peers_sq (sub : T ⊆ D.primeFactors) (hn : q ∉ T) :
    IsSquare (modulus T:ℚ_[q]) :=
  modulus_square fun r hr => g.peers q e _ (sub hr) (by rintro rfl;exact hn hr)

lemma peers_at (sub : T ⊆ D.primeFactors) (hn : q ∈ T) :
    IsSquare ((modulus T:ℚ_[q]) * q) := by
  have z : modulus T = q * modulus (T.erase q) := (mul_prod_erase T id hn).symm
  rw [z,Nat.cast_mul]
  convert (g.peers_sq e ((erase_subset _ _).trans sub) (notMem_erase _ _)).mul (.sq (q:ℚ_[q])) using 1
  ring

lemma whole : IsSquare ((D:ℚ_[q])*q) := by
  have hs := g.peers_at e Subset.rfl e
  rwa [show modulus D.primeFactors = D from Nat.prod_primeFactors_of_squarefree g.sf] at hs

lemma local_strip :
    IsSquare (stripped (a:ℚ_[q]) ((U:ℚ_[q])+V)) ↔ IsSquare ((strip D a):ℚ_[q]) := by
  rw [stripped,Padic.valuation_ratCast,strip,Rat.cast_mul,Rat.cast_natCast]
  have cn : (modulus (cut D a):ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr (cut_free D a).ne_zero
  split
  next h =>
    have sq := g.peers_sq e (cut_sub D a) (by rw [cut_member e];omega)
    exact ⟨fun t => t.mul sq,fun t => sq_drop cn t sq⟩
  next h =>
    have v := g.peers_at e (cut_sub D a) (by rw [cut_member e];omega)
    have dc := sq_join (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) (g.whole e) v
    have wn : (U:ℚ_[q])+V ≠ 0 := by
      rw [← Rat.cast_add]
      apply Rat.cast_ne_zero.mpr
      have f := (g.at_D e).2.2
      intro he
      simp [he] at f
    exact sq_change wn cn (sq_link (Nat.cast_ne_zero.mpr g.sf.ne_zero) (g.w_test e) dc)

#print axioms local_strip
end FourSelmer.Local.SplitRow
