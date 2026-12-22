import ULMixed
import ULRule

/-! Exact split product with one remaining factor at the source
prime, for every admissible selection of the local evaluation points. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace
noncomputable section
namespace FourSelmer.Place.Constancy
variable {A p : ℕ} {J : Finset ℕ} {D R : ℚ} {a : Point A}

structure MixedData (A : ℕ) [Fact A.Prime] (J : Finset ℕ) (D R : ℚ) : Prop where
  away : Away A (modulus J) R
  levels : Balanced J D R
  first : Has (modulus J) D
  second : Has (modulus J) R
  integer : ∀ q : ℕ, ∀ [Fact q.Prime], ‖(D:ℚ_[q])‖ ≤ 1
  ram : ‖(D:ℚ_[A])/A‖ = 1
  ram' : ‖((D:ℚ_[A])-R)/A‖ = 1

variable [f : Fact A.Prime]

lemma minus [Fact p.Prime] (h : Recip.Allowed J) : H p (-1) (modulus J) = 1 := by
  have e := h.minus p
  rw [Recip.prime,Rat.cast_neg,Rat.cast_one] at e
  exact e

theorem other_prime [i : Fact p.Prime] (g : MixedData A J D R)
    (h : Recip.Allowed J) (he : a.N = D)
    (hp : p ≠ A) (s : MSite a R p) (j : Choices) :
    s.symbol (modulus J) = (a.mul (twiceRoot f.out.ne_zero)).symbol j (modulus J) p := by
  have hb : (modulus J:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr h.nz
  by_cases sq : IsSquare (modulus J:ℚ_[p])
  · rw [s.trivial hb sq,Point.symbol]
    split
    · next u =>
      exact (H_square_right (Point.val_ne _ (root_field j u)) hb sq).symm
    rfl
  by_cases e : SplitAt A p
  · exact mixed_split s e f.out.ne_zero hb (has_H (he.symm ▸ g.first) hb)
      (has_H g.second hb) (minus h) (he.symm ▸ g.levels p e.2.1 sq) j
  rw [Point.symbol,dite_eq_right e]
  have h2 : p ≠ 2 := by
    intro e'
    subst p
    exact sq (Units.isSquare_coe_iff.mpr (FourSelmer.Local.target_square g.away.target.eight
      (u:=Units.mk0 (modulus J:ℚ_[2]) hb) rfl))
  have hd : ¬p ∣ A := fun u => hp ((Nat.prime_dvd_prime_iff_eq i.out f.out).mp u)
  have ns : ¬IsSquare (A:ZMod p) := fun u =>
    e ⟨i.out,h2,mt (CharP.cast_eq_zero_iff _ p _).mp hd,u⟩
  have hu : ¬p ∣ modulus J := fun u => e ((g.away.target.splits p i.out u).resolve_left hd)
  exact s.inert h2 ns hu (he.symm ▸ g.integer p) ((g.away.inert p h2 ns).resolve_right sq)

theorem decompose (g : MixedData A J D R) (h : Recip.Allowed J) (he : a.N = D)
    (F : ℕ → ℂ) (hn : ∀ p : ℕ, ¬p.Prime → F p = 1)
    (loc : ∀ p : ℕ, ∀ [Fact p.Prime], ∃ s : MSite a R p, s.symbol (modulus J) = F p) :
    ∏ᶠ p, F p = (a.mul (twiceRoot f.out.ne_zero)).product choices (modulus J) * F A := by
  let b := a.mul (twiceRoot f.out.ne_zero)
  have sp : (spike A (F A)).HasFiniteMulSupport := by
    refine (Set.finite_singleton A).subset ?_
    intro q hq
    exact (show q = A from by by_contra he; exact hq (ite_eq_right he))
  have eq : ∏ᶠ q, spike A (F A) q = F A :=
    (finprod_eq_single _ A (fun _ h => ite_eq_right h)).trans (ite_eq_left rfl)
  change _ = b.product choices (modulus J) * F A
  conv => rhs; arg 2; rw [←eq]
  rw [Point.product,←finprod_mul_distrib (b.finite choices h.nz) sp]
  apply finprod_congr
  intro p
  by_cases e : p = A
  · subst p
    have n : ¬SplitAt A A := fun x => x.2.2.1 (CharP.cast_eq_zero _ _)
    simp [Point.symbol,n,spike]
  simp only [spike,ite_eq_right e,mul_one]
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨s,w⟩ := loc p
    exact w.symm.trans (other_prime g h he e s choices)
  exact (hn p hp).trans (by rw [Point.symbol,dite_eq_right (fun u => hp u.1)])

#print axioms decompose
end FourSelmer.Place.Constancy
