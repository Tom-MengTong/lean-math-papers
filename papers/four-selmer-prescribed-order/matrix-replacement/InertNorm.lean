import NormElem
import PadUnit

/-! At an odd inert prime a nonzero tangent can be treated as a norm
up to the common rational scale and a factor of -2. The argument
does not need a choice of hyperbolic coordinates. -/
namespace FourSelmer.Place
noncomputable section
variable {p A : ℕ} [Fact p.Prime] {x y b : ℚ_[p]}

lemma inert_size (ns : ¬IsSquare (A:ZMod p)) (x y : ℚ_[p]) :
    ‖x^2 - A*y^2‖ = max (‖x‖^2) (‖y‖^2) := by
  have ha := outside_unit (p:=p) (u:=A) (fun h =>
    ns (by rw [(CharP.cast_eq_zero_iff _ p _).2 h]; exact IsSquare.zero))
  rcases le_or_gt ‖x‖ ‖y‖ with le|gt
  · rw [max_eq_right (pow_le_pow_left₀ (norm_nonneg _) le _)]
    by_cases hy : y = 0
    · subst y
      have hx := norm_eq_zero.mp (le_antisymm (by simpa using le) (norm_nonneg _))
      simp [hx]
    have hz : ‖x / y‖ ≤ 1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hy)).2 le
    obtain ⟨z,he⟩ := integral hz
    have ha : PadicInt.toZMod (z^2) ≠ PadicInt.toZMod (A:ℤ_[p]) := by
      rw [map_pow,map_natCast]
      exact fun h => ns ⟨_,by rw [← h,sq]⟩
    have hs := unit_sub ha
    rw [PadicInt.coe_pow,PadicInt.coe_natCast,he] at hs
    rw [show x^2 - A*y^2 = ((x/y)^2 - A)*y^2 by field_simp,
      norm_mul,hs,one_mul,norm_pow]
  · have ne : ‖x^2‖ ≠ ‖-((A:ℚ_[p])*y^2)‖ := by
      rw [norm_neg,norm_mul,ha,one_mul,norm_pow,norm_pow]
      exact (pow_lt_pow_left₀ gt (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).ne'
    rw [sub_eq_add_neg,Padic.add_eq_max_of_ne ne,norm_neg,norm_mul,ha,one_mul,
      norm_pow,norm_pow]

lemma square_norm_sign (hp : p ≠ 2) (hb : ‖b‖ = 1)
    (hx : x ≠ 0) (e : ‖x‖ = ‖y‖^2) : H p x b = 1 := by
  have hy : y ≠ 0 := by
    intro h; rw [h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at e
    exact hx (norm_eq_zero.mp e)
  have h : ‖x/y^2‖ = 1 := by
    rw [norm_div, norm_pow,e,div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))]
  have ha := atm_units hp h hb
  rw [H_div _ (pow_ne_zero _ hy) (nz_unit hb),
    H_square_left (pow_ne_zero _ hy) (nz_unit hb) ⟨y,sq _⟩,mul_one] at ha
  exact ha

theorem inert_sign (hp : p ≠ 2) (ns : ¬IsSquare (A:ZMod p)) (hb : ‖b‖ = 1)
    (hx : x^2 - A*y^2 ≠ 0) : H p (x^2 - A*y^2) b = 1 := by
  have e := inert_size ns x y
  rcases max_choice (‖x‖^2) (‖y‖^2) with h|h
  · exact square_norm_sign hp hb hx (e.trans h)
  · exact square_norm_sign hp hb hx (e.trans h)

theorem inert_tangent (a : Point A) (hp : p ≠ 2) (ns : ¬IsSquare (A:ZMod p)) (hb : ‖b‖ = 1)
    (e : x^2 - A*y^2 = a.N) (h : a.tangent x y 1 ≠ 0) :
    H p (a.tangent x y 1) b = 1 := by
  have hn : (a.N:ℚ_[p]) ≠ 0 := by exact_mod_cast a.N_ne
  have ht := a.tangent_identity e
  have he := inert_sign hp ns hb (ht.symm ▸
    mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℚ_[p]) ≠ 0) hn) h :
      a.tangent x y 1 ^ 2 - A*((a.y:ℚ_[p])*x - a.x*y)^2 ≠ 0)
  have hn' : H p a.N b = 1 := by
    rw [← e]; exact inert_sign hp ns hb (e ▸ hn)
  rw [ht,H_mul,H_mul,atm_units hp (by rw [norm_neg]; exact double_unit hp) hb,hn',
    one_mul,one_mul] at he
  exact he

#print axioms inert_tangent
end
end FourSelmer.Place
