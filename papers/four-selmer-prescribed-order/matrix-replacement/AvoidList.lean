import AvoidDen

/-! A single primitive solution for the whole finite set of admissible
moving targets. This preserves a fixed solution at all overlap factors. -/
open Finset
namespace FourSelmer.Short
variable {A U q : ℕ}

lemma weighted_reflection {x y z : ℤ} (he : x^2-(A:ℤ)*y^2 = (U:ℤ)*z^2) (t : ℤ) :
    ((1+(U:ℤ)*t^2)*x-2*t*U*z)^2 - A*((1-(U:ℤ)*t^2)*y)^2 =
      (U:ℤ)*((1+U*t^2)*z-2*t*x)^2 := by
  have h := congrArg (fun a : ℤ => (1-(U:ℤ)*t^2)^2*a) he
  linarith only [h]

lemma Reduced.numerator_nonzero {d : Local A U} (a : Reduced d) [Fact q.Prime]
    (ha : (A:ZMod q) ≠ 0) (hd : q ∣ a.z) : (a.x:ZMod q) ≠ 0 := by
  have hz := (CharP.cast_eq_zero_iff (ZMod q) q a.z).mpr hd
  intro he
  have h := a.norm_mod q
  rw [hz,he] at h
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_sub,neg_eq_zero] at h
  have hy := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left ha)
  exact a.not_both _ (Fact.out : q.Prime)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy)

theorem Local.avoid_list (d : Local A U) (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ (2:ZMod p) ≠ 0 ∧ (A:ZMod p) ≠ 0) :
    ∃ a : Reduced d, ∀ p ∈ S, ¬ p ∣ a.z := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨a⟩ := d.solution
    exact ⟨a.toReduced,by simp⟩
  | @insert q S hq ih =>
    have hS := fun p (hp : p ∈ S) => h p (mem_insert_of_mem hp)
    obtain ⟨a,ha⟩ := ih hS
    obtain ⟨pp,h₂,hA⟩ := h q (mem_insert_self _ _)
    have : Fact q.Prime := ⟨pp⟩
    by_cases hd : q ∣ a.z
    · let t := ∏ p ∈ S, p
      have hn : ¬q ∣ t := by
        intro he
        apply hq
        have e : t.primeFactors = S := Nat.primeFactors_prod (fun p hp => (hS p hp).1)
        have ht : t ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
        rw [← e]
        exact Nat.mem_primeFactors.mpr ⟨pp,he,ht⟩
      let w : ℤ := (1+(U:ℤ)*t^2)*a.z-2*t*a.x
      have hwn : ¬ q ∣ w.natAbs := by
        have hz := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr hd
        have ht := mt (CharP.cast_eq_zero_iff (ZMod q) q _).mp hn
        have hne : (w:ZMod q) ≠ 0 := by
          simp only [w,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,hz,
            mul_zero,zero_sub]
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h₂ ht) (a.numerator_nonzero hA hd))
        exact fun H => hne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr H))
      have hw : 0 < w.natAbs := Nat.pos_of_ne_zero (fun e => hwn (e.symm ▸ dvd_zero _))
      have hw' := weighted_reflection a.eq (t:ℤ)
      change _ = (U:ℤ)*w^2 at hw'
      rw [← sq_abs w,←Int.natCast_natAbs] at hw'
      obtain ⟨g,b,_,_,_,hb⟩ := remove_content d _ _ _ hw hw'
      refine ⟨b,fun p hp hpd => ?_⟩
      have hdw : p ∣ w.natAbs := hb.symm ▸ dvd_mul_of_dvd_right hpd g
      rcases mem_insert.mp hp with rfl | hs
      · exact hwn hdw
      · have ht : p ∣ t := dvd_prod_of_mem id hs
        have he : (w:ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hdw)
        have hz := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr ht
        simp [w,hz] at he
        exact ha p hs ((CharP.cast_eq_zero_iff (ZMod p) p a.z).mp he)
    · exact ⟨a,fun p hp => (mem_insert.mp hp).elim (fun e => e.symm ▸ hd) (ha p)⟩

#print axioms Local.avoid_list
end FourSelmer.Short
