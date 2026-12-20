module

public import CasselsArithmetic.TwistMap

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
variable {r : Row} {D B : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
  (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

abbrev carry (h : Good r D) (k : Good r B) (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :=
  explicitCoeff1 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2) (atMap (K := K) τ (matchTwo h k hg)) continuous_of_discreteTopology

def Compatible (h : Good r D) (k : Good r B) (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) : Prop :=
  ∀ z, carry h k hg τ z ∈ (ordMap (Xcurve r B) K).range ↔
    z ∈ (ordMap (Xcurve r D) K).range

omit [DecidableEq K] in
theorem carry_bijective : Function.Bijective (carry h k hg τ) :=
  explicitCoeff1_bijective _ _ (atMap_bij (K := K) τ _ (matchTwo_bijective h k hg))

theorem carry_first (z : H1 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2)) :
    readT (-2*coeffA r B) (coeffT r B) K (carry h k hg τ z) =
    readT (-2*coeffA r D) (coeffT r D) K z := by
  refine carry_test _ _ _ _ _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective ?_ _
  obtain ⟨x,ex,bx⟩ := mark_bc (r := r) (D := D) τ
  obtain ⟨y,ey,by'⟩ := mark_bc (r := r) (D := B) τ
  rw [← bx,← by',atMap_base]
  apply congrArg ((Xcurve r B).torsionCoeffBaseChange τ 2)
  apply intoFour_inj
  change intoFour _ (restrictTwo (matchFour h k hg) x) = _
  rw [restriction,ex,ey,matchMarked]
variable {u : K} (e : u^2 = 5)
theorem carry_second (z : H1 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2)) :
    readP r B e (carry h k hg τ z) = readP r D e z := by
  refine carry_test _ _ _ _ _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective ?_ _
  obtain ⟨j,hj,w⟩ : ∃ j : Closure, j^2 = 5 ∧ τ j = algebraMap K (SeparableClosure K) u := by
    have t : (τ g)^2 = (algebraMap K (SeparableClosure K) u)^2 := by
      rw [← map_pow,← map_pow,hg,e,map_ofNat,map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with t|t
    · exact ⟨g,hg,t⟩
    exact ⟨-g,opposite_label hg,by rw [map_neg,t,neg_neg]⟩
  obtain ⟨x,ex,bx⟩ := root_bc h τ e hj w
  obtain ⟨y,ey,by'⟩ := root_bc k τ e hj w
  rw [← bx,← by',atMap_base]
  apply congrArg ((Xcurve r B).torsionCoeffBaseChange τ 2)
  apply intoFour_inj
  change intoFour _ (restrictTwo (matchFour h k hg) x) = _
  rw [restriction,ex,ey,map_add,matchBoth h k hg hj]


variable {L : Type} [Field L] [CharZero L] [Algebra K L] [DecidableEq L]
    (ι : SeparableClosure K →ₐ[K] SeparableClosure L) {u' : L} (hu : u'^2 = 5)
omit [DecidableEq K] in
theorem tower_carry {j : Closure} (hj : j^2 = 5)
    (tag : ι (τ j) = algebraMap L (SeparableClosure L) u') (z : XH r D K) :
    towerRead ι r B hu (carry h k hg τ z) = towerRead ι r D hu z := by
  refine tower_test ι _ _ _ _ _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective _
    (root_twice ι h hj τ hu tag) ?_ z
  rw [atMap_base,label_match h k hg hj]
  exact root_twice ι k hj τ hu tag
end Twist
end
end CasselsRelations.Arith
