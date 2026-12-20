module

public import CasselsArithmetic.AbsoluteCells
public import CasselsArithmetic.CofiniteKummer
public import CasselsArithmetic.ExactSumPlaces
public import CasselsArithmetic.WeilRestriction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Absolute
open Delta FourLift Filter
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] (τ : Places)
  {x y : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "QZ" => AddCircle (1:ℚ)
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type} [Field K] [CharZero K] (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
omit [X.IsElliptic] in
theorem loc_class (f : Lift x) :
    H1pi _ _ (Quarta.loc ι f).a = X.torsionRes ι 4 (H1pi _ _ f.a) := by
  erw [X.torsionRes_eq_explicitMap1,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply,explicitMap1_mk]
  rfl

omit [X.IsElliptic] in
theorem loc_diff (f g : Lift x) :
    diff (Quarta.loc ι f) (Quarta.loc ι g) = localRep ι (diff f g) := by
  apply Subtype.ext
  funext σ
  apply inj (X⁄K)
  rw [diff_eq]
  unfold Quarta.loc localRep
  erw [cocyclesMap1_apply,cocyclesMap1_apply,cocyclesMap1_apply,up_base,diff_eq,map_sub]

theorem loc_term (f g : Lift x) (y : Z) :
    term (localRep ι y) (Quarta.loc ι f) (Quarta.loc ι g) =
      brBaseChange ℚ K (term y f g) := by
  rw [term,term,loc_diff,local_class,local_class]
  exact (X.brBaseChange_torsionWeilBrauerPairing 2 (two_unit ℚ) ι _ _).symm

omit [X.IsElliptic] in
theorem as_point (f : Lift x) (p : f.onCurve (FourLift.identity X)) :
    (Quarta.loc ι f).onCurve (FourLift.identity _) := by
  obtain ⟨P,h⟩ := p
  refine ⟨X.pointCoeffBaseChange ι P,fun g => ?_⟩
  change ((Quarta.loc ι f).a.val g).val = _
  unfold Quarta.loc
  erw [cocyclesMap1_apply,X.coe_torsionCoeffBaseChange]
  change ∀ σ, (f.a.val σ).val = _ at h
  erw [h,map_sub,X.pointCoeffBaseChange_smul ι]

theorem restricted (f : Lift x) (u : IsUnit ((4:ℕ) : K))
    (e : X.torsionRes ι 4 (H1pi _ _ f.a) ∈ ((X⁄K).kummerMap 4 u).range) :
    (Quarta.loc ι f).onCurve (FourLift.identity _) := by
  rw [← loc_class] at e
  rw [WeierstrassCurve.range_kummerMap,AddMonoidHom.mem_ker,QuotientAddGroup.mk'_apply,
    explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff] at e
  obtain ⟨P,h⟩ := e
  refine ⟨P,fun σ => ?_⟩
  have w := h σ
  erw [cocyclesMap1_apply,WeierstrassCurve.torsionCoeffIncl_apply] at w
  exact w.symm

theorem support {t : S} {c : MS.LocalBr} {f : Lift x} (e : H1pi _ _ y = t.val)
    (j : Cells τ f y c) : Function.HasFiniteSupport (MS.finiteInv c) := by
  have ev : ∀ᶠ p : Nat.Primes in cofinite, c (.finite p.val p.property) = 0 := by
    filter_upwards [cofinite_kummer X (by decide : (4:ℕ) ≠ 0) (H1pi _ _ f.a)] with p hp
    let _ : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨b,u,z⟩ := j (finitePlace p.val)
    rw [← z]
    exact choice_zero u (restricted _ f _ (hp _)) (FourLift.kummer τ _ e _)
  apply (eventually_cofinite.mp ev).subset
  intro p hp he
  exact hp ((ExactSum.finite_zero c p).mpr he)

end Absolute
end
end CasselsRelations.Arith
