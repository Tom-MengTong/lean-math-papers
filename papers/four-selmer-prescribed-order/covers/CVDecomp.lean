import CVLabels
import CVCombine
import CVSection
import CVTorsion
/-! A literal formulation of hypothesis (L). No group isomorphism,
dimension, selected pivots, pairing, or off-diagonal value is supplied. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] [W.IsCharNeTwoNF]
  {τ : QFinPlaces} {σ : QRealPlace} {U V : ℚ} {p N n t : ℕ} {m : List ℕ} {d : Frame (n+1)}

def ProductClass (U V : ℚ) (m : List ℕ) (I : Finset ℕ × Finset ℕ) (x : Two W τ σ) : Prop :=
  let A := (labelOf m I.1 : ℚ)
  let B := (labelOf m I.2 : ℚ)
  Represents x U V (A*B) B A

/-- Each allowed pair occurs. Each Selmer element is represented by
exactly one allowed pair modulo the rational two-torsion Kummer image. -/
structure FullAt (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    (τ : QFinPlaces) (σ : QRealPlace) (U V : ℚ) (p N : ℕ) (m : List ℕ) : Prop where
  occurs : ∀ I, admissibleSets p N m I → ∃ x : Two W τ σ, ProductClass U V m I x
  covers : ∀ s : Two W τ σ, ∃! I, admissibleSets p N m I ∧
    ∃ x, ProductClass U V m I x ∧ s - x ∈ torsionPart W τ σ

lemma ProductClass.unique {I : Finset ℕ × Finset ℕ} {x y : Two W τ σ}
    (h : ProductClass U V m I x) (g : ProductClass U V m I y)
    (e : Family.Separated W.toAffine U V) : x = y := by
  unfold ProductClass at h g
  exact Represents.compare h g e (i:=1) (j:=1) (k:=1)
    (by simp) (by simp) (by simp)

lemma FullAt.section_map (L : FullAt W τ σ U V p N m)
    (e : Family.Separated W.toAffine U V) (a : Aligned t p N m d)
    (hf : Squarefree N) (ht : N.primeFactors.card = t) (nd : m.Nodup) :
    ∃ r : Space d.a d.b →+ Two W τ σ, ∀ x,
      ProductClass U V m (supportsOf t N m d x) (r x) := by
  choose r hr using fun x => L.occurs _ (a.sets_ok hf ht x)
  have add (x y : Space d.a d.b) : r (x+y) = r x + r y := by
    obtain ⟨h,g⟩ := a.labels nd x y
    exact Represents.combine e (hr x) (hr y) (hr (x+y)) h g
  exact ⟨AddMonoidHom.mk' r add,hr⟩

lemma FullAt.unique_indices (L : FullAt W τ σ U V p N m)
    (e : Family.Separated W.toAffine U V) (a : Aligned t p N m d)
    (hf : Squarefree N) (ht : N.primeFactors.card = t) (hl : m.length = n+1)
    (r : Space d.a d.b →+ Two W τ σ)
    (hr : ∀ x, ProductClass U V m (supportsOf t N m d x) (r x)) :
    ∀ s, ∃! x, s - r x ∈ torsionPart W τ σ := by
  intro s
  obtain ⟨I,⟨hI,z,hz,hs⟩,hu⟩ := L.covers s
  obtain ⟨x,hx⟩ := a.sets_onto hf ht hl hI
  subst I
  rw [hz.unique (hr x) e] at hs
  refine ⟨x,hs,fun y hy => a.sets_inj ?_⟩
  exact hu _ ⟨a.sets_ok hf ht y,r y,hr y,hy⟩

#print axioms FullAt.section_map
#print axioms FullAt.unique_indices
end FourSelmer.Pick
