module

public import CasselsArithmetic.Patch

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places)

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

def ErrorGroup (f : A →+ B) := B ⧸ f.range
instance errorGroupAdd (f : A →+ B) : AddCommGroup (ErrorGroup f) :=
  inferInstanceAs (AddCommGroup (B ⧸ f.range))

def reduceErrors (f : A →+ B) : B →+ ErrorGroup f := mk' f.range

theorem reduce_zero (b : B) : reduceErrors f b = 0 ↔ b ∈ f.range :=
  eq_zero_iff b
end

abbrev ErrorQuotient (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) :=
  ErrorGroup (A := rawKernel ψ) (B := ∀ v, LocalError ψ v) (diagonal ψ τ)

set_option maxHeartbeats 500000 in
def tupleResidue (ψ : Isogeny W.toAffine V.toAffine) (τ : Places)
    (a : ∀ v : Place, rawKernel (ψ.baseChange (Loc v))) : ErrorQuotient ψ τ :=
  reduceErrors (A := rawKernel ψ) (B := ∀ v, LocalError ψ v) (diagonal ψ τ) (tupleClass ψ a)

theorem rep_sub {z u : rawMiddle ψ} {a b} (ha : Represents ψ τ z a) (hb : Represents ψ τ u b) :
    Represents ψ τ (z-u) (a-b) := by
  intro v
  exact (map_sub (kernelClass (ψ.baseChange (Loc v))) (a v) (b v)).trans
    ((congrArg₂ (· - ·) (ha v) (hb v)).trans
      (map_sub ((W.pointRes (τ v)).comp (pointClass ψ)) z u).symm)

set_option maxHeartbeats 600000 in
theorem tupleResidue_sub (a b : ∀ v : Place, rawKernel (ψ.baseChange (Loc v))) :
    tupleResidue ψ τ (a-b) = tupleResidue ψ τ a - tupleResidue ψ τ b := by
  have e : tupleClass ψ (a-b) = tupleClass ψ a - tupleClass ψ b := by
    funext v
    exact map_sub (mk' (ψ.baseChange (Loc v)).kummerMap.range) (a v) (b v)
  let m := reduceErrors (A := rawKernel ψ) (B := ∀ v, LocalError ψ v) (diagonal ψ τ)
  exact (congrArg m e).trans (map_sub m (tupleClass ψ a) (tupleClass ψ b))

/-- Both the global lift and the local representatives may change. -/
theorem independent_lifts {z u : rawMiddle ψ} {a b}
    (e : rawOut ψ z = rawOut ψ u) (ha : Represents ψ τ z a) (hb : Represents ψ τ u b) :
    tupleResidue ψ τ a = tupleResidue ψ τ b := by
  obtain ⟨c,hc⟩ := (raw_exact ψ (z-u)).mp ((map_sub _ z u).trans (sub_eq_zero.mpr e))
  rw [← sub_eq_zero,← tupleResidue_sub,tupleResidue,reduce_zero]
  refine ⟨c,(correct_iff ψ τ (rep_sub ψ τ ha hb) c).mp ?_⟩
  rw [hc,sub_self]
  exact zero_mem _

/-- The raw-lift condition is part of the domain, never a global assumption. -/
def liftDomain (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) :
    AddSubgroup (ψ.dual.selmerGroup (L := Loc) τ) :=
  (rawOut ψ).range.comap (ψ.dual.selmerGroup (L := Loc) τ).subtype

theorem error_exists (x : liftDomain ψ τ) :
    ∃ a, ∃ z, rawOut ψ z = x.val.val ∧ Represents ψ τ z a := by
  obtain ⟨z,hz⟩ := x.property
  obtain ⟨a,ha⟩ := local_tuple ψ τ x.val z hz
  exact ⟨a,z,hz,ha⟩

def errorValue (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (x : liftDomain ψ τ) :=
  tupleResidue ψ τ (Classical.choose (error_exists ψ τ x))

theorem errorValue_eq (x : liftDomain ψ τ) {z} (e : rawOut ψ z = x.val.val) {a}
    (h : Represents ψ τ z a) : errorValue ψ τ x = tupleResidue ψ τ a := by
  obtain ⟨u,f,g⟩ := Classical.choose_spec (error_exists ψ τ x)
  exact independent_lifts ψ τ (f.trans e.symm) g h

theorem errorValue_sub (x y : liftDomain ψ τ) :
    errorValue ψ τ (x-y) = errorValue ψ τ x - errorValue ψ τ y := by
  obtain ⟨a,z,f,g⟩ := error_exists ψ τ x
  obtain ⟨b,u,h,i⟩ := error_exists ψ τ y
  have s : rawOut ψ (z-u) = (x-y).val.val := (map_sub _ z u).trans (congrArg₂ (· - ·) f h)
  rw [errorValue_eq ψ τ _ s (rep_sub ψ τ g i),errorValue_eq ψ τ x f g,
    errorValue_eq ψ τ y h i,tupleResidue_sub]

def tupleObstruction (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) :
    liftDomain ψ τ →+ ErrorQuotient ψ τ :=
  AddMonoidHom.mk' (errorValue ψ τ) (by
    intro x y
    have s := errorValue_sub ψ τ (x+y) y
    rw [add_sub_cancel_right] at s
    exact (eq_sub_iff_add_eq.mp s).symm)

theorem tuple_zero_iff (d : ψ.degree = 2) (x : liftDomain ψ τ) :
    tupleObstruction ψ τ x = 0 ↔ obstruction ψ τ d x.val = 0 := by
  obtain ⟨a,z,f,g⟩ := error_exists ψ τ x
  change errorValue ψ τ x = 0 ↔ _
  rw [errorValue_eq ψ τ x f g,tupleResidue,reduce_zero,patch_iff ψ τ d x.val f g]

end
end CasselsRelations.Arith
