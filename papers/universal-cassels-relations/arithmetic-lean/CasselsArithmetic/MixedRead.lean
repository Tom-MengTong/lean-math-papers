module

public import CasselsArithmetic.MixedPlane
public import CasselsArithmetic.MixedOrient

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Primes Delta
variable {a b : ℚ} [(model a b).IsElliptic]
local notation "G" => AbsoluteGaloisGroup ℚ

theorem raw_chip {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A ≃+ B)
    (T x : A) : lineChip (f T) (f x) = lineChip T x :=
  chip_inj f.toAddMonoidHom f.injective _ _

theorem sub_chip {A : Type} [AddCommGroup A] (M : AddSubgroup A) (T x : M) :
    lineChip T.val x.val = lineChip T x :=
  chip_inj M.subtype M.subtype_injective _ _

theorem read_value {T : (model a b).TorsionCoeff 2} (n : T ≠ 0)
    {e : Closure} (z : ((model a b)⁄Closure).toAffine.Nonsingular e 0)
    (l : T.val = (model a b).pointCoeffEquiv (.some _ _ z))
    (σ : G) (v : σ e = e) (P : (model a b).TorsionCoeff 8)
    {x y : Closure} (H : ((model a b)⁄Closure).toAffine.Nonsingular x y)
    (f : P.val + P.val = (model a b).pointCoeffEquiv (.some _ _ H))
    (R : (model a b).TorsionCoeff 2) (d : F)
    (t : σ • P = signed d P + inc _ (up _ R)) :
    Reads σ (x-e) (d + test n R) := by
  let W := model a b
  let u := W.pointCoeffEquiv
  obtain ⟨p,hp⟩ := u.surjective P.val
  obtain ⟨r,hr⟩ := u.surjective R.val
  have t' : Point.map σ.toAlgHom p = signed d p + r := by
    apply u.injective
    rw [map_add,signed_map,hp,hr,show u (Point.map σ.toAlgHom p) = σ • u p
      from (smul_pointCoeffEquiv _ σ _).symm,hp]
    have w := congrArg Subtype.val t
    rw [coe_smul_torsionCoeff,AddSubgroup.coe_add] at w
    unfold signed at w ⊢
    by_cases i : d = 0 <;> simp only [i,ite_true,ite_false] at w ⊢ <;> exact w
  have pa : p+p = Point.some x y H := u.injective (by rw [map_add,hp,f])
  have rn : r+r = 0 := u.injective (by rw [map_add,hr,← AddSubgroup.coe_add,two_zero,map_zero];rfl)
  have k := signed_read z σ v p r (by rw [pa]; exact Point.some_ne_zero _) rn d t'
  have b' : test n R = lineChip (Point.some e 0 z) r := by
    rw [test_eval,← sub_chip,← hr,l,← raw_chip u]
  rwa [pa,Point.xCoord_some,← b'] at k

variable {X Y : WeierstrassCurve ℚ} {m : Mark X Y}

theorem signed_gap (M : Eight m) (P : X.TorsionCoeff 8)
    (Q : X.TorsionCoeff 4) (e : P+P = inc _ Q)
    (σ : G) (d : F) (t : σ • Q = signed d Q) :
    ∃ r : X.TorsionCoeff 2,
      M.action σ P = signed d P + inc _ (up _ r) ∧
      σ • M.A P = signed d (M.A P) + inc _ (up _ (m.two r)) := by
  let b := M.action σ P - signed d P
  have v : (2:ℕ) • b = 0 := by
    rw [two_smul]
    unfold b
    rw [sub_add_sub_comm,← map_add,← signed_add,e,M.old,t,signed_map,sub_self]
  let r : X.TorsionCoeff 2 := ⟨b.val,AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [← AddSubgroup.coe_nsmul,v];rfl)⟩
  have i : M.action σ P = signed d P + inc _ (up _ r) :=
    (add_sub_cancel (signed d P) (M.action σ P)).symm
  refine ⟨r,i,?_⟩
  rw [← show M.A (M.action σ P) = σ • M.A P from M.A.apply_symm_apply _,i,
    map_add,signed_map,M.base,m.on_two]

theorem halve (X : WeierstrassCurve ℚ) [X.IsElliptic] (Q : X.TorsionCoeff 4) :
    ∃ P : X.TorsionCoeff 8, P+P = inc X Q := by
  obtain ⟨p,t⟩ := (X.kummerShortExact 2 (two_unit ℚ)).proj_surjective Q.val
  rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply] at t
  have k : (8:ℕ) • p = 0 := by
    rw [show (8:ℕ) = 4*2 by rfl,mul_smul,t]
    exact AddSubgroup.torsionBy.nsmul_iff.mp Q.property
  rw [two_smul] at t
  exact ⟨⟨p,AddSubgroup.torsionBy.nsmul_iff.mpr k⟩,Subtype.ext t⟩

end Mixed
end
end CasselsRelations.Arith
