module

public import CasselsArithmetic.ResiduePairGood
public import CasselsArithmetic.ScaleSilent

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ResiduePair
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [ppr : Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "G" => AbsoluteGaloisGroup R
local notation "U" => KummerCoeff R 2
local notation "C" => Z1 G U

variable {X : WeierstrassCurve ℚ_[p]} [X.IsElliptic]
local notation "M" => X.TorsionCoeff 2
local notation "Z" => Z1 G M
local notation "P" => X.torsionWeilBrauerPairing 2 (two_unit R)
local notation "L" => X.localTateWeilPairing 2 (two_unit R)

def Isotropic (X : WeierstrassCurve R) [X.IsElliptic] : Prop :=
  ∀ x ∈ (silentMap (X.TorsionCoeff 2) (inert R)).range,
    ∀ y ∈ (silentMap (X.TorsionCoeff 2) (inert R)).range,
      X.torsionWeilBrauerPairing 2 (two_unit R) x y = 0

theorem carry {Y : WeierstrassCurve R} [Y.IsElliptic]
    (m : M →+[G] Y.TorsionCoeff 2) (i : Function.Injective m)
    (a : Isotropic Y) : Isotropic X := by
  intro x hx y hy
  rw [← Plane.brauer m i]
  exact a _ (Signed.carry_silent _ m x hx) _ (Signed.carry_silent _ m y hy)

theorem auxiliary (W : WeierstrassCurve ℚ) [W.IsElliptic] (n : ¬p ∣ 2)
    [WeierstrassCurve.IsIntegral 𝒪[R] (W⁄R)] [(integralModel 𝒪[R] (W⁄R)).IsElliptic] :
    Isotropic (W⁄R) := by
  intro x hx y hy
  rw [← inert_kummer _ (padic_residue_ne_zero n) (two_unit R) (padic_index W _ n)] at hx hy
  exact weil_kummer_zero _ _ _ hx hy

def base : Row := ⟨1,0,[],[]⟩

theorem isotropic {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic]
    (h : Good r D) {g : Closure} (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure R) (n : ¬p ∣ 2) (f : ¬p ∣ 5) :
    Isotropic ((Xcurve r D)⁄R) := by
  have w : Good base D := ⟨h.d,by decide,by decide⟩
  have k : Good base 1 := ⟨by decide,by decide,by decide⟩
  let _ : (Xcurve base D).IsElliptic := w.elliptic.2
  let _ : (Xcurve base 1).IsElliptic := k.elliptic.2
  apply carry (atMap τ (matchTwo h w hg)) (atMap_bij _ _ (matchTwo_bijective h w hg)).injective
  apply carry (atMap τ (Twist.matchTwo w k hg))
    (atMap_bij _ _ (Twist.matchTwo_bijective w k hg)).injective
  obtain ⟨u,z⟩ := good (r := base) n f (show ¬p ∣ 1 from ppr.out.not_dvd_one)
    (show ¬p ∣ 1 from ppr.out.not_dvd_one) (D := 1) ppr.out.not_dvd_one
  exact auxiliary _ n

end ResiduePair
end
end CasselsRelations.Arith
