import XDRemove

/-! Exact information needed at a twisting prime. Only the prime factors
of the affine value are still missing from the labels at this stage. -/
open Finset
noncomputable section
namespace FourSelmer.Local.SplitRow
variable {p N D L K q : ℕ} {U V a b c : ℚ}
    (g : SplitRow p N D L K U V) [Fact q.Prime] (e : q ∈ D.primeFactors)
include g e

lemma move_test {X : ℚ_[q]} {r : ℕ} (hx : X ≠ 0) (hr : r ≠ 0)
    (h : ¬q ∣ r) (t : IsSquare (X*((D:ℚ_[q])*r))) :
    IsSquare (X*((U:ℚ_[q])+V)) ↔ jacobiSym (r:ℤ) q = 1 := by
  have wn : (U:ℚ_[q])+V ≠ 0 := by
    rw [←Rat.cast_add]
    apply Rat.cast_ne_zero.mpr
    intro he
    have v := (g.at_D e).2.2
    simp [he] at v
  have dn : (D:ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr g.sf.ne_zero
  have nq : q ≠ 2 := by have := g.pool q e;omega
  rw [sq_change wn dn (g.w_test e),← nat_symbol nq h]
  exact sq_same (mul_ne_zero hx dn) (Nat.cast_ne_zero.mpr hr) (by rw [mul_assoc];exact t)

lemma read (t : EveryTriple U V a b c) (normP : padicValRat p a % 2 = 0) :
    (padicValRat q c % 2 = 1 → jacobiSym (p:ℤ) q = 1) ∧
    (IsSquare ((strip D a):ℚ_[q]) ↔
      padicValRat q b % 2 = 0 ∨ jacobiSym (N:ℤ) q = 1) := by
  obtain ⟨i,j,k⟩ := g.at_D e
  have nq : q ≠ 2 := by have := g.pool q e;omega
  have h := (t.at_prime q).triple nq (g.minus e)
    (by rwa [Padic.valuation_ratCast]) (by rwa [Padic.valuation_ratCast])
    (by rwa [←Rat.cast_add,Padic.valuation_ratCast])
    ((g.local_strip e).mpr (g.old_sq e (g.second_old t normP)))
  have hp := (Fact.out : q.Prime).coprime_iff_not_dvd.mp
    (g.away.of_dvd_left (Nat.mem_primeFactors.mp e).2.1)
  obtain ⟨qp,qn⟩ := no_part hp
  rw [g.move_test e (Rat.cast_ne_zero.mpr t.hu) g.prime.ne_zero qp (g.u_test e),
      g.move_test e (Rat.cast_ne_zero.mpr t.hv) g.free.ne_zero qn (g.v_test e),
      g.local_strip e,Padic.valuation_ratCast,Padic.valuation_ratCast] at h
  exact ⟨fun hc => h.1 (by have := t.total_at q;omega),h.2⟩

#print axioms read
end FourSelmer.Local.SplitRow
