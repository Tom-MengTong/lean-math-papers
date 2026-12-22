import XSSecond

/-! The fixed conditions of §3 on one prime. The first family allows
any positive shift divisible by eight. The second clause includes gap
two and every indicated even power of two. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick

/-- The prime congruence may even be chosen separately for each row. -/
structure Application (ν : Bool) (l k : ℤ) (p : ℕ) : Prop where
  positive : 0 < k
  residue : p%8 = 3 ∨ p%8 = 5
  center : ν = true → l = -1 ∧ 8 ∣ k.natAbs ∧
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ k.natAbs → jacobiSym (-2*p:ℤ) r = -1
  fixed : ν = false → 0 < l ∧ (l.natAbs%8 = 1 ∨ l.natAbs%8 = 7) ∧
    (∀ r : ℕ, r.Prime → r ∣ l.natAbs → r%8=3 ∨ r%8=5) ∧
    ((l = 1 ∧ k = 2) ∨ ∃ v : ℕ, 2 ≤ v ∧ k.natAbs = 2^(2*v))

namespace Application
variable {p : ℕ} {ν : Bool} {l k : ℤ} (a : Application ν l k p)
include a

lemma slope : l ≠ 0 := by
  cases ν
  · exact (a.fixed rfl).1.ne'
  rw [(a.center rfl).1];decide

lemma shift_class (f : ν = false) : (∃ j : ℕ, k.natAbs = 2^j) ∧
    ((l.natAbs = 1 ∧ k.natAbs = 2) ∨ (8 ∣ k.natAbs ∧ IsSquare k.natAbs)) := by
  rcases (a.fixed f).2.2.2 with ⟨e,d⟩|⟨v,hv,e⟩
  · rw [e,d]; exact ⟨⟨1,rfl⟩,.inl ⟨rfl,rfl⟩⟩
  refine ⟨⟨2*v,e⟩,.inr ⟨?_,⟨2^v,?_⟩⟩⟩
  · rw [e]
    exact pow_dvd_pow 2 (by omega : 3 ≤ 2*v)
  rw [e,two_mul,pow_add]

lemma co : l.natAbs.Coprime k.natAbs := by
  cases ν
  · obtain ⟨j,h⟩ := (a.shift_class rfl).1
    rw [h]
    apply Nat.Coprime.pow_right
    have := (a.fixed rfl).2.1
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  rw [(a.center rfl).1];simp

lemma shift_u (m : List ℕ) :
    Urow ν l p m = ↑(2*twist m*l.natAbs*p) := by
  unfold Urow leftShift
  have hl : (l.natAbs:ℚ) = |(l:ℚ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,hl]
  cases ν
  · have h : (0:ℚ) < l := by exact_mod_cast (a.fixed rfl).1
    rw [ite_eq_right (by decide : false ≠ true),abs_of_pos h];ring
  rw [(a.center rfl).1]
  norm_num

lemma shift_w {m : List ℕ} (s : RowSize l k p (twist m)) :
    Urow ν l p m + Vrow ν l k p m =
      if ν then ↑(2*twist m*k.natAbs) else -(↑(2*twist m*k.natAbs):ℚ) := by
  have he : (affineValue l k p:ℚ) = l*(p:ℚ)+k := by
    exact_mod_cast (show (affineValue l k p:ℤ) = l*(p:ℤ)+k from Int.toNat_of_nonneg s.pos.le)
  have hk : (k.natAbs:ℚ) = (k:ℚ) := by rw [← Int.cast_natCast,← Int.eq_natAbs_of_nonneg a.positive.le]
  unfold Urow Vrow leftShift rightShift
  rw [he,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,hk]
  cases ν <;> simp <;> ring

#print axioms co
#print axioms shift_u
#print axioms shift_w
end Application
end FourSelmer.Pick
