import NHMarked

/-! A nonvacuous version of the ordered replacement bound, together
with its weighted unordered group statistic on the very same samples. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Pick FourSelmer.PrimeSample
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Completions

variable {n h : ℕ} {P Q : Finset ℕ} {l k : ℤ} {ν : Bool} {ε δ : ℝ}

def Presentation (ν : Bool) (l k : ℤ) (P Q : Finset ℕ) (h : ℕ)
    (D : Data (n+1)) : Prop :=
  ∀ m p, Input P Q (n+1) h l k m p →
    ∃ (s : RowSize l k p (twist m)) (_he : (Pick.model ν l k p (twist m)).IsElliptic),
      Reads (Pick.model ν l k p (twist m)) (Split.actual s ν) (D m p)

def Stable : PrimeSample.Estimate := fun P Q l k ν h ε =>
  ∃ n : ℕ, n+1 = 2*h ∧ ∃ D : Data (n+1),
    Presentation ν l k P Q h D ∧
    (∀ τ σ ρ, CurveData τ σ ν l k P Q h D ρ) ∧
    Universal ν l k P Q h D ∧
    Observe.comparison P Q l k (good P l k h) D (width l k) ε ∧
    ∀ (τ : QFinPlaces) (σ : QRealPlace) (ρ : CasselsRelations.Arith.Places) (D' : Data (n+1)),
      CurveData τ σ ν l k P Q h D' ρ ∨ Restricted τ σ ν l k P Q h D' →
      ∀ m p, Input P Q (n+1) h l k m p → D m p = D' m p

def Simultaneous : PrimeSample.Estimate := fun P Q l k ν h ε =>
  Stable P Q l k ν h ε ∧ Estimate P Q l k ν h ε


theorem assemble (pos : 0 < h)
    (size : ∀ m p, Input P Q (2*h) h l k m p → RowSize l k p (twist m))
    (H : MatrixBound P Q l k ν h ε) (b : ε ≤ δ) : Stable P Q l k ν h δ := by
  let n := 2*h-1
  have hn : n+1 = 2*h := by unfold n; omega
  obtain ⟨⟨D,e⟩,t⟩ := H n hn
  obtain ⟨a,g,u⟩ := t finiteChoice realChoice cupChoice D (e _ _ _)
  refine ⟨n,hn,D,?_,e,a,fun w v f j => (g w v f j).trans b,u⟩
  intro m p i
  have s := size m p (hn ▸ i)
  obtain ⟨he,_⟩ := e finiteChoice realChoice cupChoice m p i
  refine ⟨s,he,reads (τ:=finiteChoice) (σ:=realChoice) s (fun ρ => ?_)⟩
  obtain ⟨_,r⟩ := e finiteChoice realChoice ρ m p i
  exact r

theorem raise_error (a : Estimate P Q l k ν h ε) (b : ε ≤ δ) :
    Estimate P Q l k ν h δ :=
  ⟨a.1,a.2.1,a.2.2.1,fun α w u x y z => (a.2.2.2 α w u x y z).trans b⟩

#print axioms assemble
end FourSelmer.Completions
