module

public import CasselsArithmetic.MarkedFormula

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Plane
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K}
  [X.IsElliptic] {m : ℕ}

abbrev Coh (X : WeierstrassCurve K) (m : ℕ) :=
  H1 (AbsoluteGaloisGroup K) (X.TorsionCoeff m)

/-- Normalize a torsion index to two without changing the curve. -/
def idx (X : WeierstrassCurve K) (e : m = 2) : Coh X m ≃+ Coh X 2 := by
  subst m
  exact AddEquiv.refl _

omit [CharZero K] [X.IsElliptic] in
theorem idx_test (e : m = 2)
    (χ : X.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] KummerCoeff K 2)
    (x : Coh X m) :
    tests (W := X) χ (idx X e x) =
      explicitCoeff1 _ _ (reindex (W := X) e χ) continuous_of_discreteTopology x := by
  subst m
  rfl

theorem idx_cup (e : m = 2) (u : IsUnit (m : K)) (x y : Coh X m) :
    X.torsionWeilBrauerPairing 2 (two_unit K) (idx X e x) (idx X e y) =
      X.torsionWeilBrauerPairing m u x y := by
  subst m
  rfl

theorem idx_kummer [DecidableEq K] (e : m = 2) (u : IsUnit (m : K)) (x : Coh X m) :
    idx X e x ∈ (X.kummerMap 2 (two_unit K)).range ↔ x ∈ (X.kummerMap m u).range := by
  subst m
  rfl

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

omit [W.IsElliptic] in
theorem res_idx {n : ℕ} (d : m = 2) (e : n = 2)
    (f : W.TorsionCoeff m →+ (W⁄K).TorsionCoeff n)
    (s : ∀ g x, f (absoluteGaloisGroupMap τ g • x) = g • f x)
    (h : ∀ x, (f x).val = W.pointCoeffBaseChange τ x.val) (z : Coh W m) :
    W.torsionRes τ 2 (idx W d z) = idx (W⁄K) e
      (explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) f continuous_of_discreteTopology s z) := by
  subst n
  subst m
  have eq : f = W.torsionCoeffBaseChange τ 2 :=
    AddMonoidHom.ext fun x => Subtype.ext ((h x).trans (W.coe_torsionCoeffBaseChange τ 2 x).symm)
  subst f
  rw [W.torsionRes_eq_explicitMap1 τ 2]
  rfl

omit [W.IsElliptic] [V.IsElliptic] in
theorem idx_loc (ψ : Isogeny W.toAffine V.toAffine) (d : ψ.degree = 2) (z : rawMiddle ψ) :
    W.torsionRes τ 2 (idx W d z) = idx (W⁄K) ((local_degree ψ K).trans d) (middleRes ψ τ z) :=
  res_idx τ d _ (middleChange ψ τ) (middleChange_smul ψ τ) (fun _ => rfl) z

end Plane
end
end CasselsRelations.Arith
