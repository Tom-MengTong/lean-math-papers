import XDNear

/-! The reverse precision test at 2 for two nonzero elements of
the same valuation in the same squareclass. -/
open TauCeti FourSelmer.Place
namespace FourSelmer.Local
variable {x y z : ℚ_[2]}

lemma valuation_two : (2:ℚ_[2]).valuation = 1 := Padic.valuation_p (p:=2)

lemma square_unit_mod_eight {u : ℤ_[2]} (hu : IsUnit u) (hs : IsSquare (u:ℚ_[2])) :
    PadicInt.toZModPow 3 u = 1 := by
  have e := (isSquare_coe_iff_mem_unitsPrincipal_three hu.unit).mp (by rwa [IsUnit.unit_spec])
  rwa [mem_unitsPrincipal_iff_toZModPow,IsUnit.unit_spec] at e

lemma square_sub_one (hx : x ≠ 0) (hn : x-1 ≠ 0)
    (hv : x.valuation = 0) (hs : IsSquare x) : 3 ≤ (x-1).valuation := by
  have n : ‖x‖ = 1 := by rw [Padic.norm_eq_zpow_neg_valuation hx,hv,neg_zero,zpow_zero]
  obtain ⟨u,rfl⟩ := integral n.le
  have e : u-1 ∈ RingHom.ker (PadicInt.toZModPow (p:=2) 3) := by
    rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero]
    exact square_unit_mod_eight (PadicInt.isUnit_iff.mpr n) hs
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at e
  obtain ⟨v,hv⟩ := e
  have e' := congrArg (fun x : ℤ_[2] => (x:ℚ_[2])) hv
  change (u:ℚ_[2])-1 = 2^3*(v:ℚ_[2]) at e'
  have h := mul_ne_zero_iff.mp (e'.symm.trans_ne hn)
  have hv' := (Padic.norm_le_one_iff_val_nonneg (v:ℚ_[2])).mp v.property
  rw [e',Padic.valuation_mul h.1 h.2,Padic.valuation_pow,valuation_two]
  omega

lemma square_digits (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : y = x+z) (hv : y.valuation = x.valuation) (hs : IsSquare (x*y)) :
    x.valuation + 3 ≤ z.valuation := by
  have h : y/x-1 = z/x := by rw [he];field_simp;ring
  have u := div_ne_zero hy hx
  have v : (y/x).valuation = 0 := by
    rw [div_eq_mul_inv,Padic.valuation_mul hy (inv_ne_zero hx),Padic.valuation_inv,hv,add_neg_cancel]
  have s : IsSquare (y/x) := by
    convert hs.div (.sq x) using 1
    field_simp
  have e := square_sub_one u (h.trans_ne (div_ne_zero hz hx)) v s
  rw [h,div_eq_mul_inv,Padic.valuation_mul hz (inv_ne_zero hx),Padic.valuation_inv] at e
  omega

#print axioms square_digits
end FourSelmer.Local
