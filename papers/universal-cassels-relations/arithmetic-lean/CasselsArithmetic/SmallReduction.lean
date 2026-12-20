module

public import CasselsArithmetic.UnitReduction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {r : Row} {D : ℕ} [(model (coeffA r D) (coeffB r D)).IsElliptic]
local notation "A" => coeffA r D
local notation "B" => coeffB r D
local notation "K" => ℚ_[2]

theorem signed_unit {x : K} (hx : x ≠ 0) (e : EvenVal x) :
    hit A B x ∨ hit A B (-x) := by
  have five : hit A B (5:K) :=
    hit_five (k := (r.W:K)^2*D) (by unfold coeffB;push_cast;ring)
  have neg : IsSquare (-15:K) := by
    simpa using (square_eight (z := -15) (by decide))
  rcases four_classes e with t|t|t|t
  · exact .inl (hit_square hx t)
  · exact .inl (five.square_mul_iff hx (by rwa [mul_comm]))
  · apply Or.inr
    exact five.square_mul_iff (neg_ne_zero.mpr hx) (by
      convert (t.mul neg).div (show IsSquare (9:K) from ⟨3,by norm_num⟩) using 1
      ring)
  · exact .inr (hit_square (neg_ne_zero.mpr hx) (by
      convert (t.mul neg).div (show IsSquare (225:K) from ⟨15,by norm_num⟩) using 1
      ring))

theorem dyadic_step {x : K} (hx : x ≠ 0) :
    ∃ z : ℤ, (z.natAbs = 1 ∨ z.natAbs = 2) ∧ hit A B (x*z) := by
  rcases valuation_step hx with e|e
  · rcases signed_unit (r:=r) (D:=D) hx e with h|h
    · exact ⟨1,.inl rfl,by simpa using h⟩
    · exact ⟨-1,.inl rfl,by simpa using h⟩
  · rcases signed_unit (r:=r) (D:=D) (mul_ne_zero hx (by norm_num)) e with h|h
    · exact ⟨2,.inr rfl,by simpa using h⟩
    · exact ⟨-2,.inr rfl,by simpa using h⟩

section
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]

theorem nonsquare_choice (hp : 2 < p) {x u : R} (hx : x ≠ 0) (e : EvenVal x)
    (hu : ‖u‖ = 1) (ns : ¬IsSquare u) : IsSquare x ∨ IsSquare (x*u) := by
  obtain ⟨v,t,i,rfl⟩ := e.normal hx
  let w : ℤ_[p] := ⟨u,hu.le⟩
  have j := (i.map PadicInt.toZMod).ne_zero
  have m := ((PadicInt.isUnit_iff.mpr (show ‖w‖ = 1 from hu)).map PadicInt.toZMod).ne_zero
  have s : IsSquare (t^2) := ⟨t,sq _⟩
  by_cases l : IsSquare (PadicInt.toZMod v)
  · exact .inl (((unit_square hp j).mpr l).mul s)
  have n := mt (unit_square hp m).mpr ns
  have k := (unit_square hp (show PadicInt.toZMod (v*w) ≠ 0 by
    rw [map_mul];exact mul_ne_zero j m)).mpr (by rw [map_mul];exact nonsq_pair l n)
  rw [PadicInt.coe_mul] at k
  right
  rw [mul_right_comm]
  exact k.mul s

theorem odd_line_step (hp : 2 < p) {x u t : R} (hx : x ≠ 0)
    (hu : ‖u‖ = 1) (ns : ¬IsSquare u) (ht : ‖t‖ = ‖(p:R)‖)
    (m : hit A B t) : hit A B x ∨ hit A B (x*u) := by
  have nu := norm_pos_iff.mp (show 0 < ‖u‖ by rw [hu];norm_num)
  have nt := norm_pos_iff.mp (show 0 < ‖t‖ by rw [ht];exact uniformizer_pos)
  rcases valuation_step hx with e|e
  · rcases nonsquare_choice hp hx e hu ns with a|a
    · exact .inl (hit_square hx a)
    · exact .inr (hit_square (mul_ne_zero hx nu) a)
  have et := e.congr (show ‖x*(p:R)‖ = ‖x*t‖ by rw [norm_mul,norm_mul,ht])
  rcases nonsquare_choice hp (mul_ne_zero hx nt) et hu ns with a|a
  · exact .inl (m.square_mul_iff hx (by rwa [mul_comm]))
  · exact .inr (m.square_mul_iff (mul_ne_zero hx nu) (by rwa [← mul_assoc,mul_comm t x]))

end
end
end CasselsRelations.Arith
