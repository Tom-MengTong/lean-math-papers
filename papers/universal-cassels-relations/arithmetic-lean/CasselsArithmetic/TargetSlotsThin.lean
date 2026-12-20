module

public import CasselsArithmetic.TargetSlotsUnits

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
variable {W : WeierstrassCurve ℚ} [W.IsElliptic]
  (φ : Isogeny W.toAffine (Xcurve r D).toAffine) (d : φ.degree = 2) (τ : Places)
  {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]

include h s v in
theorem uniformizer (on : retained q p) :
    2 < p ∧ ∃ z : R, ‖z‖ = ‖(p:R)‖ ∧ hit A B z := by
  rcases on with rfl | ⟨i,rfl⟩
  · exact ⟨by decide,5,by norm_num,
      hit_five (k := 4*(r.N.natAbs:ℚ_[5])*D) (by unfold coeffT;push_cast;ring)⟩
  obtain ⟨g,t⟩ := s.roots
  obtain ⟨u,m,_⟩ := t.lift_root i
  have e : (u : ℚ_[q i])^2 = 5 := by
    rw [← PadicInt.coe_pow,m]
    simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := q i) 5
  obtain ⟨_,ha,_,hb⟩ := norm_coefficients (t.large i) t.sf (t.dv i) (s.away v i)
  have odd : 2 < q i := by have := t.large i; omega
  have root := target_root r D _ e
  have nm := (image_line odd root ha hb (square_coefficients r D e).2).1
  obtain ⟨w,eq,gp⟩ := project_root root (h.roots_ne e).2
  exact ⟨odd,_,nm,w,eq,_,gp⟩

include h s v c in
theorem two_classes (p : ℕ) [Fact p.Prime] :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ x : ℚ_[p], x ≠ 0 →
      hit A B x ∨ hit A B (x*z) := by
  by_cases j : retained q p
  · obtain ⟨hp,t,ht,mt⟩ := uniformizer h s v j
    obtain ⟨z,hz,nz⟩ := nonsquare_integer hp
    have ne : z ≠ 0 := by intro a;rw [a,Int.cast_zero,norm_zero] at hz;exact zero_ne_one hz
    exact ⟨z,ne,fun _ hx => odd_pair hp hx hz nz ht mt⟩
  have np := (Fact.out : p.Prime).ne_zero
  refine ⟨p,by exact_mod_cast np,fun x hx => ?_⟩
  rw [Int.cast_natCast]
  rcases valuation_step hx with l|l
  · exact .inl (outside h c s v j hx l)
  · exact .inr (outside h c s v j (mul_ne_zero hx (Nat.cast_ne_zero.mpr np)) l)

include d h s v c τ in
theorem thin (p : ℕ) [Fact p.Prime] : ThinSlot (LocalError φ (finitePlace p)) := by
  obtain ⟨η,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (φ.natCard_kerCoeff_eq_degree.trans d) (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨z,nz,t⟩ := two_classes h c s v p
  obtain ⟨b,eb⟩ := intRow_exists φ j nz
  refine ⟨diagonal φ τ b (finitePlace p),fun y => ?_⟩
  obtain ⟨x,nx,a⟩ := slot_read φ d h.only_two.2 j τ p y
  rcases t x nx with k|k
  · obtain ⟨u,eu⟩ := intRow_exists φ j (by decide : (1:ℤ) ≠ 0)
    have r := (a 1 u eu).mp (by simpa using k)
    exact .inl (r.trans ((intRow_zero φ d h.only_two.2 j τ eu p).mpr
      (hit_square (by simp) (by simp))))
  exact .inr ((a z b eb).mp k)

end TargetSlots
end
end CasselsRelations.Arith
