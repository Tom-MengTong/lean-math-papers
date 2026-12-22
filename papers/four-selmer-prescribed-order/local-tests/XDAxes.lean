import XDErase

/-! With the affine primes eliminated, read the W and Y axes from
the third and second coordinates. At p the third stripped class is a
square. At every affine prime the second class is a square. -/
open Finset FourSelmer.Pick
noncomputable section
namespace FourSelmer.Local
variable {p N D L K r q : ℕ} {U V a b c : ℚ} {m : List ℕ}

lemma BaseRow.moving (g : BaseRow p N D L K U V) (t : EveryTriple U V a b c)
    (sn : ∀ q ∈ N.primeFactors, padicValRat q a % 2 = 0)
    (e : q ∈ N.primeFactors) [Fact q.Prime] :
    IsSquare (b:ℚ_[q]) := by
  have hq := away_two g.odd (Nat.mem_primeFactors.mp e).2.1
  have i := (g.at_N e).2.1
  exact ((t.at_prime q).ac.simple hq (by rw [neg_val,Padic.valuation_ratCast,i])
    (by rw [Padic.valuation_ratCast,sn q e])).1 (by
      rw [Padic.valuation_ratCast,(g.parity_N t e).2,sn q e])

namespace SplitRow
variable (g : SplitRow p N D L K U V) (t : EveryTriple U V a b c)
    (normP : padicValRat p a % 2 = 0)
include g t normP

lemma W_axis : positiveLabel p D (cut D c) := by
  refine ⟨cut_sub _ _,?_⟩
  intro q h
  obtain ⟨e,f⟩ := mem_filter.mp h
  let _ : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors e⟩
  exact (g.read e t normP).1 f

lemma Y_axis (sa : On (2*L) (strip D a)) : positiveLabel N D (cut D b) := by
  refine ⟨cut_sub _ _,?_⟩
  intro q h
  obtain ⟨e,f⟩ := mem_filter.mp h
  let _ : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors e⟩
  exact ((g.read e t normP).2.mp
    (g.old_sq e (sa.enlarge (dvd_mul_right _ _)))).resolve_left (by omega)

lemma third_p [Fact p.Prime] : IsSquare ((strip D c):ℚ_[p]) := by
  have sc : IsSquare (c:ℚ_[p]) := ((t.at_prime p).simple g.p2
    (by rw [Padic.valuation_ratCast,g.at_p.1])
    (by rw [Padic.valuation_ratCast,normP])).1 (by
      rw [Padic.valuation_ratCast,(g.parity_p t normP).1])
  rw [strip,Rat.cast_mul,Rat.cast_natCast]
  apply sc.mul
  have hn := g.prime.coprime_iff_not_dvd.mp g.dP.symm
  apply (nat_symbol g.p2 (fun e => hn (e.trans (cut_dvd _ _)))).mpr
  apply NormGrid.product_symbol
  intro q he
  have gq := g.pool q (cut_sub D c he)
  rw [jacobiSym.quadratic_reciprocity_one_mod_four
    (by omega : q % 4 = 1) (g.prime.odd_of_ne_two g.p2)]
  exact (g.W_axis t normP).2 q he

lemma admissible (sa : On (2*L) (strip D a))
    (sn : ∀ q ∈ N.primeFactors, padicValRat q a % 2 = 0)
    (sb : IsSquare (strip D b)) :
    admissibleLabel p N D (cut D c,cut D b) := by
  refine ⟨g.W_axis t normP,g.Y_axis t normP sa,column_condition g.odd
    (fun q h => by have := g.pool q (cut_sub D b h);omega)
    (g.dN.of_dvd_left (cut_dvd _ _)) ?_⟩
  intro q e
  let _ : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors e⟩
  have nd := g.at_other e
  apply (nat_symbol (away_two g.odd (Nat.mem_primeFactors.mp e).2.1)
    (fun h => nd (h.trans (cut_dvd _ _)))).mp
  have h := sq_map (K:=ℚ_[q]) sb
  rw [strip,Rat.cast_mul,Rat.cast_natCast,mul_comm] at h
  exact sq_drop (Rat.cast_ne_zero.mpr t.hb) h (g.moving t sn e)

#print axioms W_axis
#print axioms third_p
#print axioms admissible
end SplitRow
end FourSelmer.Local
