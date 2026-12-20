module

public import CasselsArithmetic.OuterCover

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology QuotientAddGroup
open Isogeny.Hom (ofIsogeny)

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
  (y : ψ.dual.selmerGroup (L := Loc) τ)

theorem argument_zero (v : Place) :
    localArgument ψ τ v y = 0 ↔ ψ.dual.kerRes (τ v) y.val = 0 := by
  let A := (ψ.dual.kerRes (τ v)).comp (ψ.dual.selmerGroup (L := Loc) τ).subtype
  let f := A.codRestrict (ψ.dual.baseChange (Loc v)).kummerMap.range fun x =>
    (ψ.dual.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap (L := Loc) τ).mp x.property v
  have m (β : Isogeny (V⁄(Loc v)).toAffine (W⁄(Loc v)).toAffine)
      (e : β = ψ.dual.baseChange (Loc v)) :
      (Eq.mpr (congrArg (fun γ : Isogeny (V⁄(Loc v)).toAffine (W⁄(Loc v)).toAffine =>
        ψ.dual.selmerGroup (L := Loc) τ →+ γ.kummerMap.range) e) f) y = 0 ↔
      ψ.dual.kerRes (τ v) y.val = 0 := by
    subst β
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  exact m _ (Isogeny.dual_map ψ (algebraMap ℚ (Loc v))).symm

theorem detect_by_dual {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {m : ℕ} (e : m = 2) (P : A →+ B →+ ZMod m)
    (ont : Function.Surjective P) (k : ∀ b : B, (2:ℕ) • b = 0) (b : B) :
    (∀ a, ZMod.ringEquivCongr e (P a b) = 0) ↔ b = 0 := by
  subst m
  constructor
  · intro h
    apply (binary_separate (AddMonoidHom.id B) k b).mp
    intro χ
    obtain ⟨a,rfl⟩ := ont χ
    exact (map_eq_zero_iff _ (ZMod.ringEquivCongr (rfl : 2 = 2)).injective).mp (h a)
  · rintro rfl a;rw [map_zero,map_zero]

set_option maxHeartbeats 900000 in
theorem read_zero (p : ℕ) [Fact p.Prime] :
    readAt ψ τ d y ⟨p,Fact.out⟩ = 0 ↔ ψ.dual.kerRes (τ (finitePlace p)) y.val = 0 := by
  let φ := ψ.baseChange ℚ_[p]
  let e := (local_degree ψ ℚ_[p]).trans d
  have k : ∀ b : φ.dual.kummerMap.range, (2:ℕ) • b = 0 :=
    fun b => Subtype.ext (h1_killed φ.dual (φ.degree_dual.trans e) b.val)
  rw [← argument_zero ψ τ y,AddMonoidHom.ext_iff]
  exact detect_by_dual (A := rawKernel φ ⧸ φ.kummerMap.range) (B := ↥φ.dual.kummerMap.range)
    e (tateError φ e) (tateError_onto φ e) k
    (localArgument ψ τ (finitePlace p) y)


theorem read_add (z : ψ.dual.selmerGroup (L := Loc) τ) (p : Nat.Primes) :
    readAt ψ τ d (y+z) p = readAt ψ τ d y p + readAt ψ τ d z p := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  apply AddMonoidHom.ext
  exact fun b => map_add (testAt ψ τ d p.val b) y z

set_option maxHeartbeats 900000 in
theorem read_scalar
    {η : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}
    (j : Function.Bijective η) {u : ℚˣ}
    (e : explicitCoeff1 _ _ η continuous_of_discreteTopology y.val = value u)
    (p : ℕ) [Fact p.Prime] :
    readAt ψ τ d y ⟨p,Fact.out⟩ = 0 ↔ IsSquare (algebraMap ℚ ℚ_[p] (u:ℚ)) := by
  let ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p] := τ (finitePlace p)
  let φ := ψ.dual.baseChange ℚ_[p]
  have k : φ.degree = 2 := (local_degree ψ.dual ℚ_[p]).trans (ψ.degree_dual.trans d)
  obtain ⟨ξ,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ_[p])
    (φ.natCard_kerCoeff_eq_degree.trans k) (natCard_kummerCoeff (two_unit ℚ_[p]))
  rw [read_zero]
  let a : rawKernel φ := ψ.dual.kerRes ι y.val
  let f := explicitCoeff1 _ _ ξ continuous_of_discreteTopology
  let w := Units.map (algebraMap ℚ ℚ_[p] : ℚ →* ℚ_[p]) u
  have eq : f a = value w := two_restrict ι ψ.dual j i y.val u e
  change a = 0 ↔ IsSquare (w:ℚ_[p])
  rw [← value_zero_iff,← eq,map_eq_zero_iff f (explicitCoeff1_bijective _ _ i).injective]

end
end CasselsRelations.Arith
