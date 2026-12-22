import ZTChange
import CasselsArithmetic.OldUnitUnramified
import CasselsArithmetic.CofiniteKummer

/-! At almost all odd places a pair of unit coordinates imposes the
Kummer condition. This assertion is uniform in the two global classes. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith Classical
open TauCeti ContCohomology ValuativeRel Filter
namespace FourSelmer.Patch
open Plane
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
variable {p : ℕ} [hp : Fact p.Prime]
local notation "R" => ℚ_[p]

theorem silent_at {V : WeierstrassCurve R} [V.IsElliptic] (D : Flat V)
    (o : 2 < p) (z : Coh V 2)
    (a : UnitClass (D.extract D.a z)) (b : UnitClass (D.extract D.b z)) :
    z ∈ (silentMap (V.TorsionCoeff 2) (inert R)).range := by
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    refine ⟨⟨c,?_⟩,rfl⟩
    intro g hg
    apply D.inject
    exact Prod.ext (((OldUnit.projected o c _).mp a g hg).trans (map_zero _).symm)
      (((OldUnit.projected o c _).mp b g hg).trans (map_zero _).symm)

variable {X : WeierstrassCurve ℚ} [X.IsElliptic] (D : Flat X)

def Regular (X : WeierstrassCurve ℚ) [X.IsElliptic] (q : Nat.Primes) : Prop :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  2 < q.val ∧ ∃ _ : WeierstrassCurve.IsIntegral 𝒪[ℚ_[q.val]] (X⁄ℚ_[q.val]),
    (integralModel 𝒪[ℚ_[q.val]] (X⁄ℚ_[q.val])).IsElliptic

theorem almost (X : WeierstrassCurve ℚ) [X.IsElliptic] :
    ∀ᶠ p : Nat.Primes in cofinite, Regular X p := by
  filter_upwards [cofinite_good X,eventually_prime_away (2 : ℤ) (by decide)] with q h e
  exact ⟨lt_of_le_of_ne q.property.two_le (fun i => e (by rw [←i]; norm_num)),h⟩

theorem good_unit (j : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure R)
    (h : Regular X ⟨p,hp.out⟩)
    (x : Coh X 2) (u v : ℚˣ) (a : D.extract D.a x = value u) (b : D.extract D.b x = value v)
    (i : ‖algebraMap ℚ R u.val‖ = 1) (k : ‖algebraMap ℚ R v.val‖ = 1) :
    X.torsionRes j 2 x ∈ (ordMap X R).range := by
  obtain ⟨o,hi,he⟩ := h
  change 2 < p at o
  have t : ¬p ∣ 2 := fun e => o.not_ge (Nat.le_of_dvd (by decide) e)
  change X.torsionRes j 2 x ∈ ((X⁄R).kummerMap 2 (two_unit R)).range
  rw [inert_kummer _ (padic_residue_ne_zero t) _ (padic_index X _ t)]
  apply silent_at (base j D) o
  · exact ⟨_,class_commutes j D D.pa _ _ a,1,by simpa using i⟩
  exact ⟨_,class_commutes j D D.pb _ _ b,1,by simpa using k⟩

#print axioms silent_at
#print axioms good_unit
end FourSelmer.Patch
