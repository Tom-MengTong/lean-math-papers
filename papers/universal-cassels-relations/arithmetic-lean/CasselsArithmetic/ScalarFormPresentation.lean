module

public import CasselsArithmetic.BalanceParity
public import CasselsArithmetic.BalanceSize

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarForm
open Primes CasselsRelations.Frame
open Isogeny.Hom (ofIsogeny)
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => Xcurve r D
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000
variable {τ : Places} {n : ℕ}
variable (b : Vec n →ₗ[F] (J → F))

include c a v s in
/-- Any coordinate system for the right kernel gives a complete set
of reduced scalar Selmer representatives. -/
theorem right [(X).IsElliptic] [(Y).IsElliptic]
    (ib : Function.Injective b) (pb : ∀ w, passes D q w 0 0 ↔ ∃ x, b x = w)
    (ψ : Isogeny (X).toAffine (Y).toAffine) (d : ψ.degree = 2)
    (ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
    (j : Function.Bijective ξ) :
    FullFamily ψ.dual τ h.only_two.2 ξ b (fun _ => 0) q := by
  have d' := ψ.degree_dual.trans d
  have f' := isogeny_five (V := Y) (a := -2*coeffA r D) (b := coeffT r D)
    ψ.dual d' h.only_two.2 j (k := 4*(r.N.natAbs:ℚ)*D) (by unfold coeffT;ring)
  have ex := (Flexible.exhausted h c a v s).2
  have e := Flexible.local_iff h c a v s
  exact Balance.reduced (V := Y) (a := -2*coeffA r D) (b := coeffT r D)
    ψ.dual τ h.only_two.2 s.sp d' j f' ex b ib (fun _ => 0) (by intros;simp) (by
      intro w A
      rw [(e w A).1]
      exact and_congr_right fun eq => eq.symm ▸ pb w)

end ScalarForm
end
end CasselsRelations.Arith
