import SplitSymbol

/-! Local evaluation off the target, including all overlap targets
(which ramify at their own place). -/
open Finset FourSelmer.Short FourSelmer.Short.Polar FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
open scoped Classical
variable {A U p q : ℕ} {d : Short.Local A U} (a : Reduced d) (b : Choices)

lemma away_num (hb : d.r = b.atPrime A) (h : SplitAt A p) (hq : q % 4 = 1)
    (hc : ¬ p ∣ q) :
    letI : Fact p.Prime := ⟨h.1⟩
    H p (entry a (root b h)) q = if p ∈ markedSet a d then jac q p else 1 := by
  let : Fact p.Prime := ⟨h.1⟩
  have he : PadicInt.toZMod (entry a (root b h)) = (a.x:ZMod p)+d.r p*a.y := by
    rw [residue,root_res,hb]; rfl
  have hr : PadicInt.toZMod (root b h) ≠ 0 := by
    rw [root_res]
    exact b.ne h.1 h.sign
  by_cases hz : PadicInt.toZMod (entry a (root b h)) = 0
  · rw [entry_mark a h.2.1 (root_sq b h) hr hz hc,H_free h.2.1 hq hc d.freeU]
    simp [markedSet,index,←he,hz]
  · rw [H_unit_nat h.2.1 hz hc]
    simp [markedSet,index,←he,hz]

def mult (q p : ℕ) := (if p ∈ markedSet a d then jac q p else 1) *
    (jac q p ^ a.z.factorization p)

lemma away_split (hb : d.r = b.atPrime A) (h : SplitAt A p) (hq : q % 4 = 1)
    (hc : ¬ p ∣ q) : factor a b q p = mult a q p := by
  let : Fact p.Prime := ⟨h.1⟩
  rw [factor,dite_eq_left h]
  have hn : (q:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [H_div _ (Nat.cast_ne_zero.mpr a.pos.ne') hn,away_num a b hb h hq hc,
    H_natural h.2.1 hq hc a.pos.ne']
  rfl

lemma away_nonsplit (hs : ¬ SplitAt A p) (h₂ : jac q 2 = 1) : mult a q p = 1 := by
  have h : p ∉ markedSet a d := fun he => hs (norm_split d (mem_filter.mp he).1)
  rw [mult,ite_eq_right h,one_mul]
  by_cases he : p = 2
  · rw [he,h₂,one_pow]
  by_cases pp : p.Prime
  · let : Fact p.Prime := ⟨pp⟩
    have hd : ¬ p ∣ a.z := fun hd => hs (denom_split a he hd)
    rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]
  · rw [Nat.factorization_eq_zero_of_not_prime _ pp,pow_zero]

theorem away (hb : d.r = b.atPrime A) (hq : q % 4 = 1) (pq : q.Prime)
    (h₂ : jac q 2 = 1) (hne : p ≠ q) :
    factor a b q p = mult a q p := by
  by_cases h : SplitAt A p
  · exact away_split a b hb h hq fun hd => hne ((Nat.dvd_prime pq).mp hd |>.resolve_left h.1.ne_one)
  · rw [factor,dite_eq_right h,away_nonsplit a h h₂]

#print axioms away
end
end FourSelmer.Place
