module

public import CasselsArithmetic.TwistPatch

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist
variable {r : Row} {D B : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve r B).IsElliptic]
    (h : Good r D) (k : Good r B)

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {f : Site n I → ℕ} {S : Finset ℕ}
    (c : Certified r o.d) (v : covered o r) (a : Aligned o L f D) (b : Aligned o L f B)
    (t : Update D B S)
    {x y : ℤ} (ux : UnitsAt S x) (uy : UnitsAt S y)

variable (τ : Places)
  [(model (coeffA r D) (coeffB r D)).IsElliptic]
  [(model (coeffA r B) (coeffB r B)).IsElliptic]
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (χ : Isogeny (Xcurve r B).toAffine (model (coeffA r B) (coeffB r B)).toAffine)
  (d : ψ.degree = 2) (e : χ.degree = 2)
  (ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
  (η : (ofIsogeny χ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
  (i : Function.Bijective ξ) (j : Function.Bijective η)
local notation "U" => ψ.dual.selmerGroup (L := Loc) τ
local notation "V" => χ.dual.selmerGroup (L := Loc) τ
local notation "R" => readSel ψ.dual τ ξ
local notation "T" => readSel χ.dual τ η
local notation "P" => fullTate ψ τ d (right_of_real ψ τ d (real_full h ψ d))
local notation "Q" => fullTate χ τ e (right_of_real χ τ e (real_full k χ e))

include h k c v a b t ux uy d e i j
set_option maxHeartbeats 1600000 in
/-- Variation of the full isogeny pairing at fixed scalar readings.
Only the new inert primes contribute. -/
theorem variation (x₀ y₀ : U) (x₁ y₁ : V)
    (rx : ∃ u : ℚˣ, (u:ℚ) = x ∧ R x₀ = value u)
    (ry : ∃ u : ℚˣ, (u:ℚ) = y ∧ R y₀ = value u)
    (hx : R x₀ = T x₁) (hy : R y₀ = T y₁) :
    P x₀ y₀ + change S x y = Q x₁ y₁ := by
  obtain ⟨g,hg⟩ := IsAlgClosed.exists_pow_nat_eq (5:Closure) (show 0 < 2 by decide)
  obtain ⟨C,H⟩ := Plane.exists_witness h ψ d τ ξ i x₀ y₀
  have old := Plane.total h ψ d τ ξ i (real_full h ψ d) x₀ y₀ H
  obtain ⟨z,w,hz,hw,u,l,m,rfl⟩ := H
  have zx : RepresentsInt r D z x := by unfold RepresentsInt; rw [hz]; exact rx
  have wy : RepresentsInt r D w y := by unfold RepresentsInt; rw [hw]; exact ry
  obtain ⟨C',p,eq⟩ := patch h k hg c v a b t ux uy τ z w u zx wy l m
  rw [hz,hw,hx,hy] at p
  exact sum_delta (fun _ hp => (t.fresh _ hp).1) old
    (Plane.total k χ e τ η j (real_full k χ e) x₁ y₁ p) eq

end Twist
end
end CasselsRelations.Arith
