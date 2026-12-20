module

public import CasselsArithmetic.DyadicClasses

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
local notation "Z" => ℤ_[2]
local notation "R" => ℚ_[2]

variable {r : Row} {D d : ℕ} [(Xcurve r D).IsElliptic]

theorem dyadic_image (h : Good r D) (c : Certified r d) (m : D ≡ 13 [MOD 40])
    {y : R} (p : ((Xcurve r D)⁄R).toAffine.Nonsingular 12 y) (z : XH r D R) :
    let J := ordMap (Xcurve r D) R
    let T := localT (-2*coeffA r D) (coeffT r D) R
    let P := Affine.Point.some 12 y p
    z ∈ J.range ↔ z = 0 ∨ z = J T ∨ z = J P ∨ z = J T + J P := by
  intro J T P
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  obtain ⟨φ,dφ,_⟩ := h.quotient
  have cmp := same_lift (a := coeffA r D) (b := coeffB r D)
    (a' := -2*coeffA r D) (b' := coeffT r D) φ dφ h.only_two.1 h.only_two.2 (dyadic_line h c m)
    (k := (r.W:R)^2*D) (by unfold coeffB;push_cast;ring)
  constructor
  · rintro ⟨Q,rfl⟩
    let u := ((Xcurve r D)⁄R).twoDescentUnit marked_smooth marked_y Q
    have j : project Q = value u := project_value Q
    have hitQ : hit (-2*coeffA r D) (coeffT r D) (u:R) := ⟨u,rfl,Q,j⟩
    obtain ⟨v,f,hv⟩ := project_zero (a := -2*coeffA r D) (b := coeffT r D)
      (k := 4*(r.N.natAbs:R)*D) (by unfold coeffT;push_cast;ring)
    obtain ⟨w,l,hw⟩ := project_x (a := -2*coeffA r D) (b := coeffT r D) p
      (by norm_num) (z := 3) (k := 2) (by norm_num)
    change project T = value v at hv
    change project P = value w at hw
    rcases four_classes ((two_parity h c m _).2 hitQ) with e|e|e|e
    · left
      refine (cmp Q 0 ?_).trans (map_zero J)
      have e1 : value (1:Rˣ) = 0 := by unfold value; rw [map_one];rfl
      rw [j,show project (a := -2*coeffA r D) (b := coeffT r D) (K := R) 0 = 0 by simp [project],
        ← e1,value_eq_square,Units.val_one,mul_one]
      exact e
    · exact .inr (.inl (cmp Q T (by rw [j,hv,value_eq_square,f];exact e)))
    · exact .inr (.inr (.inl (cmp Q P (by rw [j,hw,value_eq_square,l];exact e))))
    · right;right;right
      rw [← map_add]
      apply cmp
      rw [show project (T+P) = project T + project P by simp [project],j,hv,hw,
        show value v + value w = value (v*w) by simp [value],value_eq_square,Units.val_mul,f,l]
      norm_num
      exact e
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,map_zero J⟩
    · exact ⟨T,rfl⟩
    · exact ⟨P,rfl⟩
    · exact ⟨T+P,map_add J _ _⟩

end
end CasselsRelations.Arith
