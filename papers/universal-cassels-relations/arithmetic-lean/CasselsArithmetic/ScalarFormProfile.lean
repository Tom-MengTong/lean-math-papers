module

public import CasselsArithmetic.ScalarFormTransport
public import CasselsArithmetic.TateMatrix
public import CasselsArithmetic.AlternatingTate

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

/-- A value on scalar coordinates is certified by a global plane
lift and local errors with the indicated total invariant. -/
def Realizes (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] (τ : Places)
    (q : J → ℕ) (b : Vec n →ₗ[F] (J → F)) (L : Alt n) : Prop :=
  ∀ x y, ∃ u z : ℚˣ, (u : ℚ) = scalar q 0 0 (b x) ∧
    (z : ℚ) = scalar q 0 0 (b y) ∧ ∃ C, Plane.Witness r D τ (value u) (value z) C ∧
      MS.Total C (ZMod.toRatAddCircle 2 (L.val x y))

variable [(Xcurve r D).IsElliptic] [(model (coeffA r D) (coeffB r D)).IsElliptic]
    (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine) (d : ψ.degree = 2)
    (ξ : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
    (i : Function.Bijective ξ)
    (m : Vec n →+ ψ.dual.selmerGroup (L := Loc) τ)
    (e : ∀ x, ∃ u : ℚˣ, (u:ℚ) = scalar q 0 0 (b x) ∧ readSel ψ.dual τ ξ (m x) = value u)
include i e
theorem profile : Realizes r D τ q b
    ⟨tateMatrix ψ τ d (real_full h ψ d) m,h.matrix_alternating ψ τ d m⟩ := by
  intro x y
  obtain ⟨u,a,s⟩ := e x
  obtain ⟨z,f,t⟩ := e y
  obtain ⟨C,w⟩ := Plane.exists_witness h ψ d τ ξ i (m x) (m y)
  refine ⟨u,z,a,f,C,?_,Plane.total h ψ d τ ξ i (real_full h ψ d) _ _ w⟩
  rwa [s,t] at w

/-- All allowed representatives give the isogeny pairing. -/
theorem identify (L : Alt n) (z : Realizes r D τ q b L) :
    L.val = tateMatrix ψ τ d (real_full h ψ d) m := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨u,a,s⟩ := e x
  obtain ⟨w,f,t⟩ := e y
  obtain ⟨u',w',a',f',C,hC,hv⟩ := z x y
  rw [← show u = u' from Units.ext (a.trans a'.symm),
      ← show w = w' from Units.ext (f.trans f'.symm),← s,← t] at hC
  apply ZMod.toRatAddCircle_injective 2
  exact hv.sum.symm.trans (Plane.total h ψ d τ ξ i (real_full h ψ d) _ _ hC).sum

end ScalarForm
end
end CasselsRelations.Arith
