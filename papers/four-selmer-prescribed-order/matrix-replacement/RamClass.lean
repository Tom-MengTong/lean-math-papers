import UnitClass
import RamPoint

/-! The ramified tangent has class 2A even if the target is ramified. -/
noncomputable section
namespace FourSelmer.Place
variable {p A : ℕ} [Fact p.Prime] {b z : ℚ_[p]} {u v : ℤ_[p]}

lemma ram_simplify (hp : p ≠ 2) (hv : ‖(v:ℚ_[p])‖ = 1)
    (e : PadicInt.toZMod v = -PadicInt.toZMod u) :
    (v:ℚ_[p])^2 - u*v ≠ 0 ∧ ∀ b : ℚ_[p], b ≠ 0 →
      H p ((v:ℚ_[p])^2 - u*v) b = H p 2 b := by
  have htwo : ((2:ℤ_[p]):ℚ_[p]) = 2 := rfl
  have h2 : PadicInt.toZMod (2:ℤ_[p]) ≠ 0 := unit_red
    (by rw [htwo]; exact double_unit hp)
  have hs : PadicInt.toZMod (v^2 - u*v) = PadicInt.toZMod (2*v^2) := by
    rw [map_sub,map_mul,map_mul,map_pow,map_ofNat,e]; ring
  have hn : PadicInt.toZMod (v^2 - u*v) ≠ 0 := by
    rw [hs,map_mul,map_pow]; exact mul_ne_zero h2 (pow_ne_zero _ (unit_red hv))
  rw [←PadicInt.coe_mul,←PadicInt.coe_pow,←PadicInt.coe_sub]
  refine ⟨lift_nz hn, fun b hb => ?_⟩
  rw [same_class hp hn hs hb,PadicInt.coe_mul,PadicInt.coe_pow,htwo,H_mul,
    H_square_left (pow_ne_zero _ (nz_unit hv)) hb ⟨_,sq _⟩,mul_one]

theorem ram_tangent (a : Point A) (hp : p ≠ 2) (ha : Squarefree A) (hd : p ∣ A)
    (hz : ‖z‖ = 1) (e : (a.N:ℚ_[p]) = -(A:ℚ_[p])*z^2) :
    ∃ w : ℚ_[p], w^2 = z^2 ∧ a.tangent 0 w 1 ≠ 0 ∧
      ∀ b : ℚ_[p], b ≠ 0 → H p (a.tangent 0 w 1) b = H p (A*2) b := by
  obtain ⟨u,v,hu,hv,hone,he⟩ := ram_root a ha hd hz e
  obtain ⟨hne,hc⟩ := ram_simplify hp hone he
  refine ⟨v,hv,?_⟩
  have eq : a.tangent 0 (v:ℚ_[p]) 1 = A*((v:ℚ_[p])^2 - (u:ℚ_[p])*v) := by
    unfold Point.tangent
    rw [e,←hv,hu]; ring
  rw [eq]
  refine ⟨mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne_zero) hne,fun b hb => ?_⟩
  rw [H_mul,H_mul,hc _ hb]

#print axioms ram_tangent
end FourSelmer.Place
