module

public import CasselsArithmetic.OddPoint

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ} {p : ℕ} [Fact p.Prime]
local notation "red" => (PadicInt.toZMod (p := p))
local notation "Qp" => ℚ_[p]
local notation "Zp" => ℤ_[p]

theorem odd_hits_admissible (h : Good r D) (c : Certified r o.d) (s : Admissible o D)
    (e : covered o r) (hp : 2 < p) (np : p ≠ 5) (out : ¬ (p ∣ D ∧ nb p 5 = 0))
    {z : Zp} (hz : IsUnit z) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
    hit (coeffA r D) (coeffB r D) (z:Qp) ∧ hit (-2*coeffA r D) (coeffT r D) (z:Qp) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  have zn := (hz.map red).ne_zero
  have pr : p.Prime := Fact.out
  by_cases sq5 : IsSquare (5:ZMod p)
  case neg =>
    exact ⟨odd_5 hp zn sq5 (k := (r.W:Qp)^2*D) (by unfold coeffB;push_cast;ring),
      odd_5 hp zn sq5 (k := 4*(r.N.natAbs:Qp)*D) (by unfold coeffT;push_cast;ring)⟩
  have nd : (D:ZMod p) ≠ 0 := by
    intro eq
    exact out ⟨(ZMod.natCast_eq_zero_iff _ _).mp eq,
      nb_zero.mpr (by simpa using sq5)⟩
  have two : (2:ZMod p) ≠ 0 := by
    simpa using nz pr (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  have five : (5:ZMod p) ≠ 0 := by
    simpa using nz pr ((Nat.coprime_primes pr (by decide : Nat.Prime 5)).mpr np)
  obtain ⟨g,hg⟩ := sq5
  obtain ⟨l,hl,el⟩ := lift_square (u := (5:Zp)) hp (by rw [map_ofNat];exact five)
    (w := g) (by rw [map_ofNat];exact hg)
  have gn : g ≠ 0 := fun k => five (by simp [hg,k])
  have l5 : (l:Qp)^2 = 5 := by
    rw [← PadicInt.coe_pow,hl]
    simpa using PadicInt.coe_natCast (p := p) 5
  have cls (a : p ∣ r.W.natAbs ∨ p ∣ r.N.natAbs) : (D:ZMod p) = o.d :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (s.2.2.of_dvd (e p pr a))
  have node (A B : ZMod p) (eq : A+B = A-B) : B = 0 := by
    apply (mul_eq_zero.mp (show 2*B = 0 by linear_combination eq)).resolve_left
    exact two
  have co : ((2:Zp):Qp) = 2 := by simpa using PadicInt.coe_natCast (p := p) 2
  have old := congrArg (fun u : ℚ => (u:Qp)) (norm_relation r D)
  push_cast at old
  constructor
  · let A : Zp := -(halfA r:Zp)*D
    let B : Zp := 2*l*r.N.natAbs*D
    apply odd_split hp (u := A+B) (v := A-B) zn
    · simp only [A,PadicInt.coe_add,PadicInt.coe_sub,PadicInt.coe_neg,PadicInt.coe_mul,
        PadicInt.coe_intCast,PadicInt.coe_natCast,coeffA,twice_half]
      push_cast
      ring
    · simp only [A,B,PadicInt.coe_add,PadicInt.coe_sub,PadicInt.coe_neg,PadicInt.coe_mul,
        PadicInt.coe_intCast,PadicInt.coe_natCast,co]
      unfold coeffT coeffA at old
      rw [twice_half] at old
      push_cast at old
      linear_combination old/4 - 4*(r.N.natAbs:Qp)^2*(D:Qp)^2*l5
    · rw [map_add,map_sub]
      intro eq
      have b := node _ _ eq
      rw [b,add_zero]
      simp only [B,map_mul,map_natCast,map_ofNat,el] at b
      have dv := (ZMod.natCast_eq_zero_iff _ _).mp
        ((mul_eq_zero.mp (mul_eq_zero.mp b |>.resolve_right nd)).resolve_left (mul_ne_zero two gn))
      intro sqr
      apply (c.atN p pr dv).2
      simp only [A,map_mul,map_neg,map_natCast,map_intCast,cls (Or.inr dv)] at sqr
      rw [twice_half]
      push_cast
      convert (show IsSquare ((2:ZMod p)^2) from ⟨2,sq 2⟩).mul sqr using 1
      ring
  · let A : Zp := (r.a:Zp)*D
    let B : Zp := 2*l*(r.W:Zp)^2*D
    apply odd_split hp (u := A+B) (v := A-B) zn
    · simp only [A,PadicInt.coe_add,PadicInt.coe_sub,PadicInt.coe_mul,
        PadicInt.coe_intCast,PadicInt.coe_natCast,coeffA]
      push_cast
      ring
    · simp only [A,B,PadicInt.coe_add,PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_pow,
        PadicInt.coe_intCast,PadicInt.coe_natCast,co]
      unfold coeffB coeffA at old
      push_cast at old
      linear_combination old - 4*(r.W:Qp)^4*(D:Qp)^2*l5
    · rw [map_add,map_sub]
      intro eq
      have b := node _ _ eq
      rw [b,add_zero]
      simp only [B,map_mul,map_natCast,map_intCast,map_pow,map_ofNat,el] at b
      have w0 : (r.W:ZMod p) = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        ((mul_eq_zero.mp (mul_eq_zero.mp b |>.resolve_right nd)).resolve_left (mul_ne_zero two gn))
      have dv : p ∣ r.W.natAbs := (ZMod.natCast_eq_zero_iff _ _).mp (by
        rcases le_total 0 r.W with t|t
        · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg t,w0]
        · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos t,Int.cast_neg,w0,neg_zero])
      simp only [A,map_mul,map_natCast,map_intCast,cls (Or.inl dv)]
      simpa using (c.atW p pr dv).2

theorem odd_hits (h : Good r D) (c : Certified r o.d) (s : Aligned o L f D)
    (e : covered o r) (hp : 2 < p) (np : p ≠ 5) (out : ∀ j, p ≠ f j)
    {z : Zp} (hz : IsUnit z) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
    hit (coeffA r D) (coeffB r D) (z:Qp) ∧ hit (-2*coeffA r D) (coeffT r D) (z:Qp) := by
  apply odd_hits_admissible h c s.admissible e hp np _ hz
  intro u
  obtain ⟨j,ej⟩ := (s.split p Fact.out).mp u
  exact out j ej.symm

end
end CasselsRelations.Arith
