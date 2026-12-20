module

public import CasselsArithmetic.PlaneRealization

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
variable {r : Row} {D B : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

omit [(Xcurve r B).IsElliptic] in
theorem label_four : intoFour _ (globalLabel h hg) = (rad_data h hg).lift4 + (rad_data h hg).lift4 := by
  apply Subtype.ext
  rw [AddSubgroup.coe_add]
  change (Xcurve r D).pointCoeffEquiv (pointAt _) = (Xcurve r D).pointCoeffEquiv
    (rad_data h hg).liftPoint + (Xcurve r D).pointCoeffEquiv (rad_data h hg).liftPoint
  rw [← map_add,(rad_data h hg).twice_lift]
  apply congrArg (Xcurve r D).pointCoeffEquiv
  unfold pointAt
  erw [Point.some.injEq]
  exact ⟨(first_sq r D hg).symm,rfl⟩

omit [(Xcurve r B).IsElliptic] in
theorem label_move (σ : AbsoluteGaloisGroup ℚ) :
    σ • globalLabel h hg = globalLabel h (mapped_label hg σ) := by
  apply Subtype.ext
  rw [coe_smul_torsionCoeff]
  simp [globalLabel,pointAt,smul_pointCoeffEquiv,Point.map_some,targetX,map_ofNat]

omit [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic] in
theorem span_four {M : Type} [AddCommGroup M] (card : Nat.card M = 4)
    {x y : M} (two : y+y = 0) (a : x ≠ 0) (b : y ≠ 0) (c : x ≠ y) (z : M) :
    z = 0 ∨ z = x ∨ z = y ∨ z = x+y := by
  let s : Finset M := {0,x,y,x+y}
  have size : s.card = 4 := by
    have w : x+y ≠ 0 := by
      intro e
      exact c (add_right_cancel (e.trans two.symm))
    simp [s,Ne.symm a,Ne.symm b,Ne.symm w,c,a,b]
  have : Finite M := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite M
  have all := Finset.eq_univ_of_card s (size.trans (card.symm.trans Nat.card_eq_fintype_card))
  have l : z ∈ s := by rw [all];simp
  simpa only [s,Finset.mem_insert,Finset.mem_singleton] using l

omit [(Xcurve r B).IsElliptic] in
theorem label_span (z : (Xcurve r D).TorsionCoeff 2) :
    let x := globalLabel h hg
    let y := globalLabel h (opposite_label hg)
    z = 0 ∨ z = x ∨ z = y ∨ z = x+y := by
  intro x y
  have double : y+y = 0 := by
    rw [← two_smul ℕ]
    exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp y.property)
  have t : intoFour _ (x+y) = marked4 (-2*coeffA r D) (coeffT r D) := by
    unfold x y
    rw [map_add,label_four,label_four,sum_marked h hg]
  dsimp only [x,y] at *
  apply span_four ((Xcurve r D).natCard_torsionCoeff (two_unit ℚ)) double
  · intro e
    exact (rad_data h hg).lift4_ne (by rw [← label_four h hg,e,map_zero])
  · intro e
    exact (rad_data h (opposite_label hg)).lift4_ne (by rw [← label_four h (opposite_label hg),e,map_zero])
  · intro e
    rw [e,double,map_zero] at t
    exact marked4_ne t.symm

end Twist
end
end CasselsRelations.Arith
