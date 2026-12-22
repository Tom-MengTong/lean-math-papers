import XSPool

/-! Discharge the old tests directly from the numerical admissibility
conditions, without specifying any local symbols at the twist primes. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {ν : Bool} {l k : ℤ}

lemma no_negative_two_product {r : ℕ} [hr : Fact r.Prime] (h2 : r ≠ 2) (e : ¬r ∣ p)
    (h : jacobiSym (-2*p:ℤ) r = -1) : ¬IsSquare (-((2:ℚ_[r])*p)) := by
  have d : ¬(r:ℤ) ∣ (-2*p:ℤ) := by
    rw [neg_mul,dvd_neg]
    exact_mod_cast Local.no_pair hr.out (Local.not_two hr.out h2) e
  have g := TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one h2 d
  rw [jacobiSym.legendreSym.to_jacobiSym,h] at g
  push_cast at g
  rw [neg_mul] at g
  exact fun s => g.mp s

lemma Application.old_test (a : Application ν l k p) (s : RowSize l k p (twist m))
    (g : Local.SplitRow p (affineValue l k p) (twist m) l.natAbs k.natAbs
      (Urow ν l p m) (Vrow ν l k p m)) :
    Local.OldCondition p (twist m) l.natAbs k.natAbs (Urow ν l p m) (Vrow ν l k p m) := by
  have w := a.shift_w s
  cases ν
  · rw [ite_eq_right (by decide : false ≠ true)] at w
    obtain ⟨hj,hv⟩ := a.shift_class rfl
    exact g.second a.residue (a.fixed rfl).2.1 (by rw [w,neg_neg]) hj hv (a.fixed rfl).2.2.1
  rw [ite_eq_left rfl] at w
  obtain ⟨l1,h8,e⟩ := a.center rfl
  have h1 : l.natAbs = 1 := by rw [l1];rfl
  rw [h1] at g ⊢
  have pos : 0 < Urow true l p m + Vrow true l k p m := by
    rw [w]
    exact Nat.cast_pos.mpr (by have := s.nonzero;have := g.shift;positivity)
  apply g.first a.residue pos h8
  intro r hr h2 hd
  apply no_negative_two_product h2 _ (e _ hr.out h2 hd)
  intro hrp
  have eq := (Nat.prime_dvd_prime_iff_eq hr.out s.prime).mp hrp
  exact s.noP (dvd_mul_of_dvd_right (eq ▸ hd) _)

#print axioms no_negative_two_product
#print axioms Application.old_test
end FourSelmer.Pick
