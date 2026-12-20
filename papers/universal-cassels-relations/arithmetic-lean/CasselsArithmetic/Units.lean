module

public import CasselsRelations.OldPlaces
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
/-! At an odd prime, reduction detects squares of units. We also keep
the residue of the lifted root, since the diagonal uses a chosen root. -/
namespace CasselsRelations.Arith
open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem small_iff (z : ℤ_[p]) : ‖z‖ < 1 ↔ PadicInt.toZMod z = 0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

theorem lift_square (hp : 2 < p) {u : ℤ_[p]} (hu : PadicInt.toZMod u ≠ 0)
    {w : ZMod p} (hw : PadicInt.toZMod u = w*w) :
    ∃ r : ℤ_[p], r^2 = u ∧ PadicInt.toZMod r = w := by
  let a : ℤ_[p] := w.val
  have ha : PadicInt.toZMod a = w := by simp [a]
  have hw0 : w ≠ 0 := fun e => hu (by rw [hw,e,zero_mul])
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (show (↑(2 : ℕ) : ZMod p) ≠ 0 from fun h =>
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let f : ℤ_[p][X] := X ^ 2 - C u
  have one : ‖aeval a f.derivative‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [small_iff]
    simpa [f,ha,one_add_one_eq_two,map_ofNat] using mul_ne_zero h2 hw0
  have small : ‖aeval a f‖ < ‖aeval a f.derivative‖ ^ 2 := by
    rw [one,one_pow,small_iff]
    simp [f,ha,hw,sq]
  obtain ⟨r,hr,hr',_⟩ := hensels_lemma small
  rw [one,small_iff,map_sub,ha,sub_eq_zero] at hr'
  exact ⟨r,sub_eq_zero.mp (by simpa [f] using hr),hr'⟩

theorem unit_square (hp : 2 < p) {u : ℤ_[p]} (hu : PadicInt.toZMod u ≠ 0) :
    IsSquare (u : ℚ_[p]) ↔ IsSquare (PadicInt.toZMod u) := by
  constructor
  · rintro ⟨v,hv⟩
    have le := PadicInt.norm_le_one u
    rw [PadicInt.norm_def,hv,norm_mul] at le
    let r : ℤ_[p] := ⟨v,show ‖v‖ ≤ 1 by nlinarith⟩
    have e : u = r*r := PadicInt.coe_inj.mp (by rw [PadicInt.coe_mul]; exact hv)
    exact ⟨PadicInt.toZMod r,by rw [e,map_mul]⟩
  · rintro ⟨w,hw⟩
    obtain ⟨r,hr,_⟩ := lift_square hp hu hw
    exact ⟨r,by rw [← hr,sq,PadicInt.coe_mul]⟩

theorem cancel_square {L : Type} [Field L] (u : L) {z : L} (hz : z ≠ 0) :
    IsSquare (z^2 * u) ↔ IsSquare u := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v/z,by rw [div_mul_div_comm,← hv,sq]; field_simp⟩
  · exact fun h => (show IsSquare (z^2) from ⟨z,sq _⟩).mul h

end CasselsRelations.Arith
