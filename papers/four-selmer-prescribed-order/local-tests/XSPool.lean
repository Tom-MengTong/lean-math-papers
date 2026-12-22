import XSCoprime

/-! The common window supplies peer splitting and splitting at every
old prime without any extra assumptions on the labels. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid FourSelmer.Place
open FourSelmer.Family.Residue
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {Q B : Finset ℕ} {ν : Bool} {l k : ℤ} {F X : ℝ}
    (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    (u : Supported B l k F X) [NeZero (8 * ∏ b ∈ B, b)]
    (hM : 8 * ∏ b ∈ B, b ≤ h)
    (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h)
    (H : Pool8 h Q)
    (hm : m ∈ tuples n Q)
include u e H hm

lemma coprime_window : (twist m).Coprime (2*l.natAbs*k.natAbs) := by
  apply Nat.coprime_of_dvd
  intro q hq hd hv
  have v : q ∈ m.toFinset := factor_mem (H.in_tuple hm) hq hd
  have w := from_tuple hm v
  have eight := H.eight q w
  rw [e] at w
  let M := 8 * ∏ b ∈ B, b
  have c := classes_allowed (M:=M) (dvd_mul_right _ _) B
  obtain ⟨i,j⟩ := u.co ((ZMod.isUnit_iff_coprime q M).mp (c.units _
    ((mem_primePool _ _ _ _).mp w).2.2.2))
  have t := Local.not_two hq (by omega)
  exact Local.no_pair hq (Local.no_pair hq t (hq.coprime_iff_not_dvd.mp i.symm))
    (hq.coprime_iff_not_dvd.mp j.symm) hv

include hb hM

theorem split_window (a : Application ν l k p) (s : RowSize l k p (twist m))
    (hc : (twist m).Coprime (p*affineValue l k p)) :
    Local.SplitRow p (affineValue l k p) (twist m) l.natAbs k.natAbs
      (Urow ν l p m) (Vrow ν l k p m) := by
  have eq := primeFactors_twist H.basic hm
  refine ⟨⟨s.prime,s.p2,s.free,?_,s.np,Int.natAbs_ne_zero.mpr a.slope,Int.natAbs_ne_zero.mpr s.k0,
      s.noP,s.noN a,(H.in_tuple hm).sqfree,hc,coprime_window u e H hm,a.shift_u m,?_,?_⟩,
    ?_,?_,?_⟩
  · rw [Nat.odd_iff]
    have := s.odd
    rw [Nat.dvd_iff_mod_eq_zero] at this
    omega
  · unfold Vrow
    rcases right_cases ν l k p with h|h
    · left;rw [h];push_cast;ring
    right;rw [h];push_cast;ring
  · rw [a.shift_w s];split <;> simp
  · intro q he
    exact H.eight _ (from_tuple hm (eq ▸ he))
  · intro q hq _ r hr hd
    have i := from_tuple hm (show q ∈ m.toFinset from eq ▸ hq)
    rw [mul_assoc] at hd
    rcases hr.dvd_mul.mp hd with h2|h'
    · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2,Nat.cast_ofNat]
      exact split_two H i
    have z := linked_old hb u hM e (Subset.refl Q)
      (Int.natCast_ne_zero.mpr hr.ne_zero) (by simpa only [Int.natAbs_natCast])
    simpa only [Int.cast_natCast] using z.at_source q i
  intro q hq _ r hr ne
  have q' : q ∈ m.toFinset := eq ▸ hq
  have r' : r ∈ m.toFinset := eq ▸ hr
  have := H.eight _ (from_tuple hm q')
  exact square_of_one (by omega) (H.together hm (List.mem_toFinset.mp r') (List.mem_toFinset.mp q') ne)

#print axioms coprime_window
#print axioms split_window
end FourSelmer.Pick
