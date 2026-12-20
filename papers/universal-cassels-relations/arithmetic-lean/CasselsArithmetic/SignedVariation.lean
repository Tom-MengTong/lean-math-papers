module

public import CasselsArithmetic.SignedPatch

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B)

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {f : Site n I → ℕ} {S : Finset ℕ}
    (c : Certified r o.d) (v : covered o r) (a : Aligned o L f D)
    (t : Twist.Update D B S)
    {x y : ℤ} (ux : Twist.UnitsAt S x) (uy : Twist.UnitsAt S y)

variable (τ : Places)
  [(Xcurve r D).IsElliptic]
  [(Xcurve r B).IsElliptic]
  (ψ : Isogeny (E r D).toAffine (Xcurve r D).toAffine)
  (χ : Isogeny (E r B).toAffine (Xcurve r B).toAffine)
  (d : ψ.degree = 2) (e : χ.degree = 2)
  (ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
  (η : (ofIsogeny χ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
  (i : Function.Bijective ξ) (j : Function.Bijective η)
local notation "U" => ψ.dual.selmerGroup (L := Loc) τ
local notation "V" => χ.dual.selmerGroup (L := Loc) τ
local notation "R" => readSel ψ.dual τ ξ
local notation "T" => readSel χ.dual τ η
local notation "P" => form ψ τ d
local notation "Q" => form χ τ e

include h k c v a t ux uy d e i j
set_option maxHeartbeats 1600000 in
/-- Variation of the full isogeny pairing at fixed scalar readings.
Assuming Kummer transport outside the new inert primes, only those primes contribute. -/
theorem variation {g : Closure} (hg : g^2 = 5) (out : Outside h k hg S τ)
    (x₀ y₀ : U) (x₁ y₁ : V)
    (rx : ∃ u : ℚˣ, (u:ℚ) = x ∧ R x₀ = value u)
    (ry : ∃ u : ℚˣ, (u:ℚ) = y ∧ R y₀ = value u)
    (hx : R x₀ = T x₁) (hy : R y₀ = T y₁) :
    P x₀ y₀ + change S x y = Q x₁ y₁ := by
  obtain ⟨C,H⟩ := exists_profile h ψ d τ ξ i x₀ y₀
  have old := profile_total h ψ d τ ξ i x₀ y₀ H
  obtain ⟨z,w,hz,hw,u,l,m,rfl,u0⟩ := H
  have zx : RepresentsInt r D z x := by unfold RepresentsInt; rw [hz]; exact rx
  have wy : RepresentsInt r D w y := by unfold RepresentsInt; rw [hw]; exact ry
  obtain ⟨C',p,eq⟩ := patch h k hg c v a t ux uy τ out z w u zx wy l u0 m
  rw [hz,hw,hx,hy] at p
  exact Twist.sum_delta (fun _ hp => (t.fresh _ hp).1) old
    (profile_total k χ e τ η j x₁ y₁ p) eq


end Signed
end
end CasselsRelations.Arith
