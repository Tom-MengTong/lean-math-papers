module

public import CasselsArithmetic.ThinSlots
public import CasselsArithmetic.Twelve

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace TargetSlots
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I} {J : Type} {q : J → ℕ}
  [(Xcurve r D).IsElliptic]
  (h : Good r D) (c : Certified r o.d) (s : ReadCover o D q) (v : covered o r)
local notation "A" => -2*coeffA r D
local notation "B" => coeffT r D
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000

include c s in
theorem dyadic {x : ℚ_[2]} (hx : x ≠ 0) (ev : EvenVal x) : hit A B x := by
  have t := twelve c ((s.admissible.2.2.of_dvd o.dvd).trans o.class40)
  have f : hit A B (5:ℚ_[2]) :=
    hit_five (k := 4*(r.N.natAbs:ℚ_[2])*D) (by unfold coeffT;push_cast;ring)
  rcases four_classes ev with u|u|u|u
  · exact hit_square hx u
  · exact f.square_mul_iff hx (by rwa [mul_comm])
  · exact t.square_mul_iff hx (by rwa [mul_comm])
  · exact (f.mul t).square_mul_iff hx (by rw [mul_comm];norm_num;exact u)

variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]

include h c v s in
theorem outside (off : ¬retained q p) {x : R} (hx : x ≠ 0) (e : EvenVal x) :
    hit A B x := by
  by_cases m : p = 2
  · subst p
    exact dyadic c s hx e
  have odd : 2 < p := by have := (Fact.out : p.Prime).two_le;omega
  obtain ⟨u,t,i,k⟩ := e.normal hx
  apply (cover_hits h c s v odd (fun e => off (.inl e))
    (fun j l => off (.inr ⟨j,l⟩)) i).2.square_mul_iff hx
  exact ⟨u*t,by rw [k];ring⟩

theorem odd_pair (hp : 2 < p) {x u t : R} (hx : x ≠ 0)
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

end TargetSlots
end
end CasselsRelations.Arith
