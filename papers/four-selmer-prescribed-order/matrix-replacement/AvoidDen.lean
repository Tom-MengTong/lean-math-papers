import ShortBranch

/-! If the first point has denominator zero modulo q, an integral
reflection produces a second one with denominator -2x modulo q.
No height bound is required for this auxiliary representative. -/
namespace FourSelmer.Short
variable {A U q : ℕ} {d : Local A U}

theorem reflection {x y z : ℤ} (he : x^2-(A:ℤ)*y^2 = (U:ℤ)*z^2) :
    ((1+(U:ℤ))*x-2*U*z)^2 - A*((1-(U:ℤ))*y)^2 = (U:ℤ)*((1+U)*z-2*x)^2 := by
  have h := congrArg (fun t : ℤ => (1-(U:ℤ))^2*t) he
  linarith

variable [Fact q.Prime]
theorem Reduced.avoid (a : Reduced d) (h2 : (2:ZMod q) ≠ 0) (ha : (A:ZMod q) ≠ 0) :
    ∃ b : Reduced d, ¬q ∣ b.z := by
  by_cases hq : q ∣ a.z
  · have hz := (CharP.cast_eq_zero_iff (ZMod q) q a.z).mpr hq
    have hx : (a.x:ZMod q) ≠ 0 := by
      intro he
      have h := a.norm_mod q
      rw [hz,he] at h
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_sub,neg_eq_zero] at h
      have hy := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left ha)
      exact a.not_both _ (Fact.out : q.Prime)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy)
    let w : ℤ := (1+(U:ℤ))*a.z-2*a.x
    have hn : (w:ZMod q) ≠ 0 := by
      simp only [w,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,
        Int.cast_ofNat,hz,mul_zero,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero h2 hx)
    have hnd : ¬q ∣ w.natAbs := fun h =>
      hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr h))
    have he := reflection a.eq
    have he' : ((1+(U:ℤ))*a.x-2*U*a.z)^2 - A*((1-(U:ℤ))*a.y)^2 =
        (U:ℤ)*(w.natAbs:ℤ)^2 := by
      rw [Int.natCast_natAbs,sq_abs]
      exact he
    have hw : 0 < w.natAbs := Nat.pos_of_ne_zero (fun h => hnd (h.symm ▸ dvd_zero _))
    obtain ⟨g,b,_,_,_,h⟩ := remove_content d _ _ w.natAbs hw he'
    exact ⟨b,fun hd => hnd (h.symm ▸ dvd_mul_of_dvd_right hd g)⟩
  · exact ⟨a,hq⟩

theorem Local.avoid (d : Local A U) (h2 : (2:ZMod q) ≠ 0) (ha : (A:ZMod q) ≠ 0) :
    ∃ b : Reduced d, ¬ q ∣ b.z := d.solution.elim fun a => a.toReduced.avoid h2 ha

#print axioms Local.avoid
end FourSelmer.Short
