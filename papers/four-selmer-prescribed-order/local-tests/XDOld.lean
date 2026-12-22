import XDCut
import XDTriple

/-! Isolating the old part of a squareclass. Only odd valuations are
tested, and no sign assumption is needed to strip a block. -/
open Finset
noncomputable section
namespace FourSelmer.Local
variable {d n q : ℕ} {a : ℚ}

/-- All nontrivial valuation parities are at primes dividing n. -/
def On (n : ℕ) (a : ℚ) : Prop :=
  a ≠ 0 ∧ ∀ q : ℕ, q.Prime → ¬ q ∣ n → padicValRat q a % 2 = 0

lemma On.shrink (h : On (d*n) a) (hd : d ≠ 0) : On n (strip d a) := by
  refine ⟨strip_ne _ h.1,fun q hq hn => ?_⟩
  by_cases t : q ∣ d
  · exact strip_inside h.1 (Nat.mem_primeFactors.mpr ⟨hq,t,hd⟩)
  rw [strip_outside h.1 hq t]
  exact h.2 q hq (fun e => (hq.dvd_mul.mp e).elim t hn)

lemma On.at_one (h : On 1 a) (ha : 0 < a) : IsSquare a := by
  refine Rat.isSquare_iff_even_factorization.mpr ⟨ha.le,fun q hq => Int.even_iff.mpr ?_⟩
  exact h.2 q hq (by simp [hq.ne_one])

lemma On.strip_all (h : On n a) (hn : n ≠ 0) : On 1 (strip n a) :=
  On.shrink (by rwa [mul_one]) hn

lemma On.negative (h : On n a) : On n (-a) := by
  exact ⟨neg_ne_zero.mpr h.1,fun q hq h' => by simpa using h.2 q hq h'⟩

lemma sq_map {K : Type*} [Field K] [CharZero K] (s : IsSquare a) :
    IsSquare (a:K) := by
  obtain ⟨x,h⟩ := s
  exact ⟨x,by rw [h,Rat.cast_mul]⟩

lemma On.split_sign (h : On 1 a) (q : ℕ) [Fact q.Prime] (hm : IsSquare (-1:ℚ_[q])) :
    IsSquare (a:ℚ_[q]) := by
  rcases lt_or_gt_of_ne h.1 with u|u
  · have s := sq_map (K:=ℚ_[q]) (h.negative.at_one (neg_pos.mpr u))
    simpa using hm.mul s
  exact sq_map (h.at_one u)

lemma modulus_square {q : ℕ} [Fact q.Prime] {T : Finset ℕ}
    (h : ∀ r ∈ T, IsSquare (r : ℚ_[q])) : IsSquare (modulus T:ℚ_[q]) := by
  induction T using Finset.induction_on with
  | empty => simp [modulus]
  | @insert r T hr ih =>
    rw [show modulus (insert r T) = r*modulus T by rw [modulus,prod_insert hr];rfl,Nat.cast_mul]
    exact (h _ (mem_insert_self _ _)).mul (ih fun _ hv => h _ (mem_insert_of_mem hv))

lemma On.split (h : On n a) (hn : n ≠ 0) (q : ℕ) [Fact q.Prime]
    (hm : IsSquare (-1:ℚ_[q]))
    (hs : ∀ r : ℕ, r.Prime → r ∣ n → IsSquare (r:ℚ_[q])) :
    IsSquare (a:ℚ_[q]) := by
  have t := (h.strip_all hn).split_sign q hm
  rw [strip,Rat.cast_mul,Rat.cast_natCast] at t
  refine sq_drop (Nat.cast_ne_zero.mpr (cut_free _ _).ne_zero) t (modulus_square ?_)
  intro r hr
  obtain ⟨g,u,_⟩ := Nat.mem_primeFactors.mp (cut_sub n a hr)
  exact hs r g u

#print axioms On.shrink
#print axioms On.split
end FourSelmer.Local
