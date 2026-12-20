module

public import CasselsArithmetic.SwapTerms

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open TauCeti.ClassFieldTheory
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)


theorem binary_eq {a b : ZMod 2} (k : a+b = 0) : a = b := by
  have e : ∀ x : ZMod 2, x + x = 0 := by decide
  exact add_right_cancel (k.trans (e b).symm)

variable (s : Function.Surjective (ψ.baseChange ℝ).kummerMap)
  (h : tateRight ψ τ d = ⊤) (x y : ψ.dual.selmerGroup (L := Loc) τ)

set_option maxHeartbeats 850000 in
include s in
/-- This is symmetry, which over F₂ does not imply alternation. -/
theorem fullTate_symmetric : fullTate ψ τ d h x y = fullTate ψ τ d h y x := by
  obtain ⟨z,ez⟩ := global_lift ψ τ d x
  obtain ⟨w,ew⟩ := global_lift ψ τ d y
  obtain ⟨a,ha⟩ := local_tuple ψ τ x z ez
  obtain ⟨b,hb⟩ := local_tuple ψ τ y w ew
  exact (fullTate_lift ψ τ d h x y ez ha).trans
    ((binary_eq (swap_terms ψ τ d ez ew ha hb s)).trans
      (fullTate_lift ψ τ d h y x ew hb).symm)

include s in
theorem fullTate_projected_right
    (p : y ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range) :
    fullTate ψ τ d h x y = 0 :=
  (fullTate_symmetric ψ τ d s h x y).trans
    (DFunLike.congr_fun (fullTate_projected ψ τ d h y p) x)

theorem Good.sum_symmetric {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic]
    [(model (coeffA r D) (coeffB r D)).IsElliptic] (g : Good r D)
    (φ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
    (e : φ.degree = 2) (σ : Places) :
    let F := fullTate φ σ e (g.tateRight_eq_top φ e σ)
    ∀ a b, F a b = F b a :=
  fullTate_symmetric φ σ e (real_full g φ e) _

end
end CasselsRelations.Arith
