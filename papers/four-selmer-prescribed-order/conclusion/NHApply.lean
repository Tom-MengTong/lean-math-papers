import NHRow
import NFSamples
import PGMatrix
import PGWeighted

/-! Express both sparse laws on the canonical rational Sha group.
The hypothesis applies on all cells and proves smoothness on each. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Gaussian FourSelmer.Fibers FourSelmer.Pick FourSelmer.PrimeSample
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Completions

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {c R ε L u v d z X : ℝ} {h : ℕ}
  {P Q : Finset ℕ} {l k : ℤ} {ν : Bool}

def finiteChoice : QFinPlaces := fun _ => IsSepClosed.lift
def realChoice : QRealPlace := IsSepClosed.lift

structure Intrinsic (ν : Bool) (l k : ℤ) (p d : ℕ) : Prop where
  smooth : (Pick.model ν l k p d).IsElliptic
  equals : letI := smooth
    canonical ν l k p d = Tower.asRow (Pick.model ν l k p d)
  groups : GroupStatement (canonical ν l k p d)

def Estimate : PrimeSample.Estimate := fun P Q l k ν h ε =>
  let D := twists (2*h) Q
  let x := canonical ν l k
  let t := width l k
  (∀ p ∈ P, ∀ d ∈ D, Intrinsic ν l k p d) ∧
  0 < P.card ∧ 0 < D.card ∧ ∀ (α w : ℕ → ℂ) (u : Test),
    (∀ p ∈ P, ‖α p‖ ≤ 1) → (∀ d ∈ D, ‖w d‖ ≤ 1) → bounded u →
    ‖∑ p ∈ P, α p * ∑ d ∈ D, w d *
      (u (t p) (x p d).r (x p d).j - starMean h (t p) u)‖ /
      ((P.card:ℝ)*D.card) ≤ ε

theorem weighted (a : Weighted P Q l k ν h ε) :
    Estimate P Q l k ν h ε := by
  have f := a finiteChoice realChoice
  rw [identify] at f
  refine ⟨fun p hp d hd => ?_,f.2⟩
  have g := f.1 p hp d hd
  exact ⟨regular g,on_curve (regular g),g⟩

theorem sparse (a : Laws R u v d z X h P Q l k ν) :
    Together.Family R u v d z X h P (twists (2*h) Q)
      (canonical ν l k) (width l k) := by
  rw [← identify finiteChoice realChoice]
  exact a _ _

theorem both (a : Smith.Full W c R ε L u v d z X h P Q l k ν) :
    Smith.Rectangles W c R ε L u v d z X h P (twists (2*h) Q)
      (canonical ν l k) (width l k) := by
  rw [← identify finiteChoice realChoice]
  exact a _ _

#print axioms weighted
#print axioms sparse
#print axioms both
end FourSelmer.Completions
