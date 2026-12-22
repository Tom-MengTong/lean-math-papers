import SplitSymbol

/-! Unit computations in the field, using reduction only on the closed
unit ball. -/
namespace FourSelmer.Place
noncomputable section
variable {p A : ℕ} [Fact p.Prime] {x y : ℚ_[p]}

lemma unit_red {u : ℤ_[p]} (hu : ‖(u:ℚ_[p])‖ = 1) : PadicInt.toZMod u ≠ 0 :=
  (isUnit_iff_ne_zero.mp ((PadicInt.isUnit_iff.mpr hu).map PadicInt.toZMod))

lemma integral (h : ‖x‖ ≤ 1) : ∃ u : ℤ_[p], (u:ℚ_[p]) = x := ⟨⟨x,h⟩,rfl⟩

lemma atm_units (hp : p ≠ 2) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    H p x y = 1 := by
  obtain ⟨u,rfl⟩ := integral hx.le
  obtain ⟨v,rfl⟩ := integral hy.le
  exact H_units hp (unit_red hx) (unit_red hy)

lemma double_unit (hp : p ≠ 2) : ‖(2:ℚ_[p])‖ = 1 := by
  have h : ¬ p ∣ 2 := fun e => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp e)
  simpa only [Nat.cast_ofNat] using
    (Padic.norm_natCast_eq_one_iff (p:=p) (n:=2)).mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h)

lemma outside_unit {u : ℕ} (h : ¬ p ∣ u) : ‖(u:ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h)

lemma nz_unit (hx : ‖x‖ = 1) : x ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)

lemma unit_sub {u v : ℤ_[p]} (he : PadicInt.toZMod u ≠ PadicInt.toZMod v) :
    ‖(u:ℚ_[p]) - v‖ = 1 := by
  rw [← PadicInt.coe_sub,PadicInt.norm_coe,← PadicInt.isUnit_iff]
  apply lift_unit
  rwa [map_sub,sub_ne_zero]

#print axioms atm_units
end
end FourSelmer.Place
