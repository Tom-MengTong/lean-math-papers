module

public import CasselsArithmetic.SignedDescent
public import CasselsArithmetic.TateMatrix

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "S" => ψ.dual.selmerGroup (L := Loc) τ


set_option maxHeartbeats 1000000 in
theorem diagonal {t : S} (Q : ThetaData ψ τ d t) (y : S) :
    form ψ τ d y t = form ψ τ d y y := by
  obtain ⟨w,e,b,r,k,f⟩ := chosen ψ τ d y
  apply binary_eq
  rw [← map_add]
  refine (f _).trans ?_
  apply binary_reciprocity (Q.q w) (Q.two w)
    ((theta_place ψ τ d Q e r .real).trans (zero_real ψ τ d k _)) _
    (read_support ψ τ d (tuple_cofinite ψ τ r) (t+y))
  intro p
  let : Fact p.val.Prime := ⟨p.property⟩
  exact theta_prime ψ τ d Q e r p.val

/-- Alternation in both isogeny directions, including when the dual
Selmer group has negative real square-class readings. -/
theorem alternating (a : W.a₁ = 0) (b : W.a₃ = 0) (y : S) :
    form ψ τ d y y = 0 := by
  obtain ⟨T,n,e⟩ := rational_kernel ψ d
  have p := ψ.pointMap_dual_pointMap T
  rw [e,(ofIsogeny ψ.dual).pointMap_zero,d,two_smul] at p
  let t := connecting ψ.dual (L := Loc) τ T
  have hz := projected ψ τ d t ⟨middle ψ (L := Loc) τ d T,middle_image ψ (L := Loc) τ d T⟩
  exact (diagonal ψ τ d (xTheta ψ τ d T a b n p.symm e) y).symm.trans
    ((symmetry ψ τ d y t).trans (DFunLike.congr_fun hz y))

def matrix (a : W.a₁ = 0) (b : W.a₃ = 0) {n : ℕ} (l : Vec n →+ S) : Alt n :=
  ⟨asMix (((form ψ τ d).comp l).compl₂ l), fun x => alternating ψ τ d a b (l x)⟩

end Signed
end
end CasselsRelations.Arith
