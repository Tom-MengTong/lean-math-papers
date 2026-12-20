module

public import CasselsArithmetic.DeltaKummer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] {X Y Z : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K
local notation "C" => Z1 G (X.TorsionCoeff 2)

variable [CharZero K] [X.IsElliptic]
local notation "T" => AddSubgroup.torsionBy X.toAffine.Point 2
local notation "δ" => X.kummerMap 2 (two_unit K)

/-- An element acting by inversion on four-torsion prevents nonzero
rational two-torsion from being divisible by two over the base. -/
theorem torsion_injective (s : G) (neg : ∀ z : X.TorsionCoeff 4, s • z = -z) :
    Function.Injective ((δ).comp (T).subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  change (δ) x.val = 0 at e
  rw [← AddMonoidHom.mem_ker,X.ker_kummerMap] at e
  obtain ⟨P,h⟩ := e
  rw [nsmulAddMonoidHom_apply] at h
  have k : (4:ℕ) • P = 0 := by
    rw [show (4:ℕ) = 2*2 by rfl,mul_smul,h]
    exact AddSubgroup.torsionBy.nsmul_iff.mp x.property
  let p : AddSubgroup.torsionBy X.toAffine.Point 4 :=
    ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr k⟩
  have t := neg (X.baseTorsionCoeff 4 p)
  rw [X.smul_baseTorsionCoeff,← map_neg] at t
  have w : p = -p := X.baseTorsionCoeff_injective 4 t
  apply Subtype.ext
  rw [← h,two_smul]
  exact eq_neg_iff_add_eq_zero.mp (congrArg Subtype.val w)

theorem rational_exhaust (s : G) (neg : ∀ z : X.TorsionCoeff 4, s • z = -z)
    (index : (nsmulAddMonoidHom (α := X.toAffine.Point) 2).range.index = Nat.card (T))
    (x : C) (h : H1pi _ _ x ∈ (δ).range) :
    ∃ w : T, (δ) w.val = H1pi _ _ x := by
  let f : T → (δ).range := fun w => ⟨(δ) w.val,w.val,rfl⟩
  have i : Function.Injective f := fun _ _ e => torsion_injective s neg (congrArg Subtype.val e)
  let _ : Finite (X.TorsionCoeff 2) :=
    Nat.finite_of_card_ne_zero (by rw [X.natCard_torsionCoeff (two_unit K)];decide)
  let _ : Finite (T) := Finite.of_injective _ (X.baseTorsionCoeff_injective 2)
  rw [← X.ker_kummerMap 2 (two_unit K)] at index
  have card : Nat.card (T) = Nat.card (δ).range :=
    index.symm.trans (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (δ)).toEquiv)
  let _ : Finite (δ).range := Nat.finite_of_card_ne_zero (by rw [← card];exact Nat.card_pos.ne')
  obtain ⟨w,e⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨i,card⟩).2 ⟨_,h⟩
  exact ⟨w,congrArg Subtype.val e⟩

end Delta
end
end CasselsRelations.Arith
