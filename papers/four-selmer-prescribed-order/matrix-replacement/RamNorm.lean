import PadUnit

/-! A rational point above a ramified norm of valuation one. The first
coordinate reduces to zero and the second is a unit. We use the
different parities of the two terms even when the input is not integral. -/
namespace FourSelmer.Place
noncomputable section
variable {A p : ℕ} [Fact p.Prime] {x y z : ℚ_[p]}

lemma unit_val (h : ‖x‖ = 1) : x.valuation = 0 := by
  have hv := (Padic.norm_le_one_iff_val_nonneg x).mp h.le
  have hu : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv,h,inv_one]
  have g := (Padic.norm_le_one_iff_val_nonneg x⁻¹).mp hu
  rw [Padic.valuation_inv] at g
  omega

lemma sqfree_val (ha : Squarefree A) (hd : p ∣ A) : (A:ℚ_[p]).valuation = 1 := by
  obtain ⟨a,rfl⟩ := hd
  have hn : ¬p ∣ a := fun h =>
    (Fact.out : p.Prime).not_isUnit (ha p (mul_dvd_mul (dvd_refl p) h))
  have hu := outside_unit hn
  rw [Nat.cast_mul,Padic.valuation_mul (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (nz_unit hu),Padic.valuation_p,unit_val hu,add_zero]

lemma ram_no_unit (ha : Squarefree A) (hd : p ∣ A) (he : x^2 = A*y) : ‖y‖ ≠ 1 := by
  intro h
  have hv := congrArg Padic.valuation he
  rw [Padic.valuation_pow,Nat.cast_ofNat,Padic.valuation_mul (Nat.cast_ne_zero.mpr ha.ne_zero)
    (nz_unit h),sqfree_val ha hd,unit_val h] at hv
  omega


lemma ram_bound_quot (ha : Squarefree A) (hd : p ∣ A) (hz : ‖z‖ = 1)
    (he : x^2 = A*(y^2-z)) : ‖y‖ = 1 := by
  rcases lt_trichotomy ‖y‖ 1 with lt|eq|gt
  · have lt' : ‖y^2‖ < ‖-z‖ := by
      rw [norm_neg,norm_pow,hz]
      exact pow_lt_one₀ (norm_nonneg _) lt (by decide)
    apply False.elim (ram_no_unit ha hd he ?_)
    rw [sub_eq_add_neg,Padic.add_eq_max_of_ne lt'.ne,max_eq_right lt'.le,norm_neg,hz]
  · exact eq
  · have hy : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans gt)
    have he' : (x/y)^2 = A*(1-z/y^2) := by
      rw [div_pow,he]; field_simp
    have lt' : ‖-(z/y^2)‖ < ‖(1:ℚ_[p])‖ := by
      rw [norm_neg,norm_div,norm_one,hz,norm_pow]
      exact (div_lt_one (by positivity)).2 (one_lt_pow₀ gt (by decide))
    apply False.elim (ram_no_unit ha hd he' ?_)
    rw [sub_eq_add_neg,Padic.add_eq_max_of_ne lt'.ne',max_eq_left lt'.le,norm_one]

lemma ram_bound (ha : Squarefree A) (hd : p ∣ A) (hz : ‖z‖ = 1)
    (he : x^2 = A*(y^2-z^2)) : ‖y‖ = 1 :=
  ram_bound_quot ha hd (by rw [norm_pow,hz,one_pow]) he

#print axioms ram_bound
end
end FourSelmer.Place
