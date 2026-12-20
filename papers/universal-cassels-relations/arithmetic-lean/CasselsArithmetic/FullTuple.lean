module

public import CasselsArithmetic.RawSection
public import CasselsArithmetic.KernelLocalization

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

theorem domain_of_injective (b : Function.Injective (kernelLocalization ψ τ)) :
    liftDomain ψ τ = ⊤ := by
  apply top_unique
  intro x _
  apply (liftDomain_iff ψ τ x).mpr
  apply b
  rw [map_zero]
  exact funext (boundary_local ψ τ x)

/-- Remove the raw-lift side condition when it is known for every input. -/
def intoLift (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (h : liftDomain ψ τ = ⊤) :
    ψ.dual.selmerGroup (L := Loc) τ →+ liftDomain ψ τ :=
  (AddMonoidHom.id _).codRestrict (liftDomain ψ τ) (fun _ => by rw [h]; trivial)

/-- The tuple class computed from any valid lift. -/
def fullTuple (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (h : liftDomain ψ τ = ⊤) :
    ψ.dual.selmerGroup (L := Loc) τ →+ ErrorQuotient ψ τ :=
  (tupleObstruction ψ τ).comp (intoLift ψ τ h)

variable (h : liftDomain ψ τ = ⊤)

theorem fullTuple_eq (x : ψ.dual.selmerGroup (L := Loc) τ) {z : rawMiddle ψ}
    (e : rawOut ψ z = x.val) {a} (r : Represents ψ τ z a) :
    fullTuple ψ τ h x = tupleResidue ψ τ a :=
  errorValue_eq ψ τ (intoLift ψ τ h x) e r

theorem fullTuple_zero (x : ψ.dual.selmerGroup (L := Loc) τ) :
    fullTuple ψ τ h x = 0 ↔ obstruction ψ τ d x = 0 :=
  tuple_zero_iff ψ τ d (intoLift ψ τ h x)

include d in
theorem fullTuple_exact : Function.Exact (ψ.selmerGroupTorsionToDual (L := Loc) τ)
    (fullTuple ψ τ h) := fun x =>
  (fullTuple_zero ψ τ d h x).trans (obstruction_exact ψ τ d x)

/-- A faithful realization of the Sha quotient as the actual image of
the tuple obstruction. The ambient product quotient can be larger. -/
theorem fullTuple_equiv :
    ∃ e : ShaDefect ψ τ d ≃+ (fullTuple ψ τ h).range, ∀ x,
      e (obstruction ψ τ d x) = (fullTuple ψ τ h).rangeRestrict x := by
  let t := fullTuple ψ τ h
  let o := obstruction ψ τ d
  have r := obstruction_onto ψ τ d
  have l : o.ker ≤ t.rangeRestrict.ker := by
    intro x hx
    exact AddMonoidHom.mem_ker.mpr (Subtype.ext
      ((fullTuple_zero ψ τ d h x).mpr (AddMonoidHom.mem_ker.mp hx)))
  let g := o.liftOfSurjective r ⟨t.rangeRestrict,l⟩
  have e : ∀ x, g (o x) = t.rangeRestrict x :=
    fun x => AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨t.rangeRestrict,l⟩ x
  have j : Function.Bijective g := by
    constructor
    · intro a b he
      obtain ⟨x,rfl⟩ := r a
      obtain ⟨y,rfl⟩ := r b
      have m : t x = t y := congrArg Subtype.val ((e x).symm.trans (he.trans (e y)))
      apply sub_eq_zero.mp
      exact (map_sub o x y).symm.trans ((fullTuple_zero ψ τ d h (x-y)).mp
        ((map_sub t x y).trans (sub_eq_zero.mpr m)))
    · intro b
      obtain ⟨x,rfl⟩ := t.rangeRestrict_surjective b
      exact ⟨_, e x⟩
  exact ⟨AddEquiv.ofBijective g j,e⟩

end
end CasselsRelations.Arith
