import FNVal
import UnitClass
import DyadicInput

/-! A relative precision test in the local field. Three digits at 2
and one elsewhere suffice. It also handles a vanishing perturbation. -/
open TauCeti FourSelmer.Place
namespace FourSelmer.Local
variable {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]}

lemma small_factor {j : ℕ} (hx : x ≠ 0) (h : j ≤ x.valuation) :
    ∃ u : ℤ_[p], x = (p : ℚ_[p])^j * u := by
  have he : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn := pow_ne_zero j he
  have e : ‖x / (p:ℚ_[p])^j‖ ≤ 1 := by
    rw [Padic.norm_le_one_iff_val_nonneg,div_eq_mul_inv,Padic.valuation_mul hx (inv_ne_zero hn),
      Padic.valuation_inv,Padic.valuation_pow,Padic.valuation_p]
    omega
  obtain ⟨u,hu⟩ := integral e
  exact ⟨u,by rw [hu,mul_div_cancel₀ _ hn]⟩

lemma principal_odd (hp : p ≠ 2) (h : 1 ≤ x.valuation) : IsSquare (1+x) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨u,rfl⟩ := small_factor (j:=1) hx (by simpa)
  have e : PadicInt.toZMod (1 + (p : ℤ_[p])*u) = 1 := by simp
  simpa only [PadicInt.coe_add,PadicInt.coe_one,PadicInt.coe_mul,PadicInt.coe_natCast,pow_one]
    using local_square hp (e.trans_ne one_ne_zero) (e ▸ IsSquare.one)

lemma principal_two (u : ℤ_[2]) : IsSquare ((1:ℚ_[2]) + 2^3*u) := by
  have red : PadicInt.toZMod (1 + (2:ℤ_[2])^3*u) = 1 := by
    simp only [map_add,map_mul,map_one,map_pow,map_ofNat]
    rw [show (2:ZMod 2) = 0 by decide]
    norm_num
  have h := lift_unit (red.trans_ne one_ne_zero)
  have m : h.unit ∈ unitsPrincipal 2 3 := by
    rw [mem_unitsPrincipal_iff_toZModPow,IsUnit.unit_spec,map_add,map_one,map_mul,map_pow,map_ofNat,
      show (2:ZMod (2^3))^3 = 0 by decide,zero_mul,add_zero]
  have e := (isSquare_coe_iff_mem_unitsPrincipal_three h.unit).2 m
  rw [IsUnit.unit_spec] at e
  exact_mod_cast e

lemma principal (h : (if p = 2 then 3 else 1 : ℤ) ≤ x.valuation) : IsSquare (1+x) := by
  split at h
  · subst p
    by_cases hx : x = 0
    · rw [hx,add_zero]; exact IsSquare.one
    obtain ⟨u,rfl⟩ := small_factor (j:=3) hx (by simpa)
    exact principal_two u
  · exact principal_odd (by assumption) h

lemma nearby (hx : x ≠ 0)
    (h : y ≠ 0 → x.valuation + (if p = 2 then 3 else 1 : ℤ) ≤ y.valuation) :
    IsSquare ((x+y)*x) := by
  by_cases hy : y = 0
  · rw [hy,add_zero,←sq]; exact .sq _
  have e : IsSquare (1+y/x) := by
    apply principal
    rw [div_eq_mul_inv,Padic.valuation_mul hy (inv_ne_zero hx),Padic.valuation_inv]
    have := h hy
    omega
  convert e.mul (.sq x) using 1
  field_simp

#print axioms nearby
end FourSelmer.Local
