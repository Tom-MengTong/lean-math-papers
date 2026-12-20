module

public import CasselsArithmetic.OddPoint

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {r : Row} {D d : ℕ}
theorem mod8_data (c : Certified r d) (e : D ≡ 13 [MOD 40]) :
    halfA r * D ≡ 1 [ZMOD 8] ∧ (r.N.natAbs * D : ℤ)^2 ≡ 1 [ZMOD 8] := by
  have nx : ¬ 2 ∣ r.x.natAbs := by
    have := (Nat.coprime_two_right.mp (c.unit10.of_dvd_right (by decide : 2 ∣ 10)))
    exact Nat.not_even_iff_odd.mpr this ∘ even_iff_two_dvd.mpr
  have y := c.evenY
  have x : r.x % 2 = 1 := by omega
  have b : r.B % 2 = 0 := by unfold Row.B; rw [Int.mul_emod, y];simp
  have a : r.A % 2 = 1 := by
    unfold Row.A
    rw [Int.add_emod, Int.sub_emod, Int.mul_emod r.x, Int.mul_emod (5*r.x),
      Int.mul_emod (5*r.y),x,y]
    norm_num
  have finite : ∀ i j : ZMod 8, i.val % 2 = 1 → j.val % 2 = 0 →
      5*(i*i+2*i*j+5*j*j)*5 = 1 ∧ ((i*i-5*j*j)*5)^2 = 1 := by decide
  have av := ZMod.val_intCast (n := 8) r.A
  have bv := ZMod.val_intCast (n := 8) r.B
  simp only [Nat.cast_ofNat] at av bv
  have t := finite r.A r.B (by omega) (by omega)
  have dd : (D : ZMod 8) = 5 := ((ZMod.natCast_eq_natCast_iff D 13 8).mpr
    (e.of_dvd (by decide))).trans (by decide)
  constructor
  · apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
    unfold halfA
    push_cast
    rw [dd]
    exact t.1
  · rw [mul_pow, Int.natCast_natAbs,sq_abs,← mul_pow]
    apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
    unfold Row.N
    push_cast
    rw [dd]
    exact t.2

theorem red_square {z : ℤ_[2]} (k : ℕ) (h : IsSquare (z:ℚ_[2])) :
    IsSquare (PadicInt.toZModPow k z) := by
  obtain ⟨x,hx⟩ := h
  have le := PadicInt.norm_le_one z
  rw [PadicInt.norm_def,hx,norm_mul] at le
  let y : ℤ_[2] := ⟨x,show ‖x‖ ≤ 1 by nlinarith⟩
  exact IsSquare.map _ (show IsSquare z from ⟨y,PadicInt.coe_inj.mp
    (by rw [PadicInt.coe_mul]; exact hx)⟩)

set_option maxHeartbeats 1200000 in
theorem forbidden32 : ∀ z : ZMod 32, z.val % 4 = 3 → ∀ h : ZMod 32, h.val % 8 = 1 →
    ∀ t : ZMod 32, ¬IsSquare (z*((z*t^2+h)^2-20)) := by decide +kernel

theorem obstruction32 {z H C : ℤ} (e : (z:ZMod 4) = -1) (h : H ≡ 1 [ZMOD 8])
    (c : C^2 ≡ 1 [ZMOD 8]) (t : ℤ_[2]) :
    ¬IsSquare ((z:ℚ_[2])*(((z:ℚ_[2])*(t:ℚ_[2])^2+H)^2-20*C^2)) := by
  intro sqr
  have s := red_square (z := z*((z*t^2+H)^2-20*C^2)) 5 (by
    simp only [PadicInt.coe_mul,PadicInt.coe_sub,PadicInt.coe_add,PadicInt.coe_pow,
      PadicInt.coe_intCast, show ((20:ℤ_[2]):ℚ_[2]) = 20 by
        simpa using PadicInt.coe_natCast (p := 2) 20]
    exact sqr)
  change IsSquare ((PadicInt.toZModPow (p := 2) 5 _ : ZMod 32)) at s
  simp only [map_mul,map_sub,map_pow,map_add,map_intCast,map_ofNat] at s
  have ce : 20*(C:ZMod 32)^2 = 20 := by
    have u : 20*C^2 ≡ 20 [ZMOD 32] := by
      rw [Int.modEq_iff_dvd] at c ⊢
      obtain ⟨k,hk⟩ := c
      exact ⟨5*k,by linear_combination 20*hk⟩
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 32).mpr u
  rw [ce] at s
  have a : z ≡ -1 [ZMOD 4] := (ZMod.intCast_eq_intCast_iff _ _ 4).mp (by simpa using e)
  have u := ZMod.val_intCast (n := 32) z
  have v := ZMod.val_intCast (n := 32) H
  simp only [Nat.cast_ofNat] at u v
  unfold Int.ModEq at a h
  exact forbidden32 z (by omega) H (by omega) _ s

end
end CasselsRelations.Arith
