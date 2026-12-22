import PolarNorm

/-! Even order away from 2AU. If all four polar forms vanished,
the three coordinate products would vanish. A zero last coordinate
of one primitive point then kills both first coordinates of the other. -/
namespace FourSelmer.Short.Polar
variable {A U p : ℕ} {d d' : Local A U} (a : Reduced d) (b : Reduced d')
  {s : ℤ} [Fact p.Prime]

lemma together (hx : (a.x:ZMod p) = 0) (hy : (a.y:ZMod p) = 0) : False :=
  a.not_both _ (Fact.out : Nat.Prime p)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy)

lemma no_zero (ha : (A:ZMod p) ≠ 0) (hz : (a.z:ZMod p) = 0)
    (hx : (a.x:ZMod p)*b.x = 0) (hy : (a.y:ZMod p)*b.y = 0) : False := by
  have h := a.norm_mod p
  rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_eq_zero] at h
  have ny : (a.y:ZMod p) ≠ 0 := fun he =>
    together a (eq_zero_of_pow_eq_zero (h.trans (by rw [he]; norm_num))) he
  have nx : (a.x:ZMod p) ≠ 0 := fun he =>
    mul_ne_zero ha (pow_ne_zero 2 ny) (h.symm.trans (by rw [he]; norm_num))
  exact together b ((mul_eq_zero.mp hx).resolve_left nx) ((mul_eq_zero.mp hy).resolve_left ny)

theorem companion (hs : s^2 = 1)
    (h2 : (2:ZMod p) ≠ 0) (ha : (A:ZMod p) ≠ 0) (hu : (U:ZMod p) ≠ 0)
    (hl : (L a b s : ZMod p) = 0) :
    (M a b s : ZMod p) ≠ 0 ∨ (N a b s : ZMod p) ≠ 0 ∨ (R a b s : ZMod p) ≠ 0 := by
  by_contra! he
  obtain ⟨hm,hn,hr⟩ := he
  have hx : (a.x:ZMod p)*b.x = 0 := by
    have h : (2:ZMod p)*(X a b) = 0 := by
      rw [show (2:ZMod p)*(X a b) = (L a b s:ZMod p)+(R a b s:ZMod p) by
        simp only [L,R,Int.cast_add,Int.cast_sub]; ring,hl,hr,add_zero]
    simpa only [X,Int.cast_mul] using (mul_eq_zero.mp h).resolve_left h2
  have hy : (a.y:ZMod p)*b.y = 0 := by
    have h : (2:ZMod p)*(Y a b) = 0 := by
      rw [show (2:ZMod p)*(Y a b) = (N a b s:ZMod p)-(L a b s:ZMod p) by
        simp only [L,N,Int.cast_add,Int.cast_sub]; ring,hn,hl,sub_zero]
    rw [Y,Int.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc (A:ZMod p)] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)).resolve_left ha
  have hz : (a.z:ZMod p)*(s*b.z) = 0 := by
    have h : (2:ZMod p)*(Z a b s) = 0 := by
      rw [show (2:ZMod p)*(Z a b s) = (M a b s:ZMod p)-(L a b s:ZMod p) by
        simp only [L,M,Int.cast_add,Int.cast_sub]; ring,hm,hl,sub_zero]
    simp only [Z,Int.cast_mul,Int.cast_natCast,mul_assoc (U:ZMod p)] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)).resolve_left hu
  have ns : (s:ZMod p) ≠ 0 := by
    have he : (s:ZMod p)^2 = 1 := by rw [←Int.cast_pow,hs,Int.cast_one]
    intro h
    rw [h] at he
    norm_num at he
  rcases mul_eq_zero.mp hz with h|h
  · exact no_zero a b ha h hx hy
  · exact no_zero b a ha ((mul_eq_zero.mp h).resolve_left ns)
      ((mul_comm _ _).trans hx) ((mul_comm _ _).trans hy)

theorem ordinary (hs : s^2 = 1)
    (h2 : ¬ p ∣ 2) (ha : ¬ p ∣ A) (hu : ¬ p ∣ U) (hl : L a b s ≠ 0) :
    ord p (L a b s) % 2 = 0 := by
  by_cases hv : (L a b s:ZMod p) = 0
  · have e : (2:ZMod p) ≠ 0 := by
      simpa using mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2
    rcases companion a b hs e (mt (CharP.cast_eq_zero_iff _ p A).mp ha)
        (mt (CharP.cast_eq_zero_iff _ p U).mp hu) hv with hm|hn|hr
    · rw [via hl hm (LM a b s hs),Nat.factorization_eq_zero_of_not_dvd ha]
      omega
    · rw [via hl hn (LN a b s hs),Nat.factorization_eq_zero_of_not_dvd hu]
      omega
    · have hh := LR a b s hs
      rw [←Nat.cast_mul] at hh
      have h : ¬p ∣ A*U := mt (Fact.out : Nat.Prime p).dvd_mul.mp (not_or.mpr ⟨ha,hu⟩)
      rw [via hl hr hh,Nat.factorization_eq_zero_of_not_dvd h]
      omega
  · rw [ord0 hv]

#print axioms ordinary
end FourSelmer.Short.Polar
