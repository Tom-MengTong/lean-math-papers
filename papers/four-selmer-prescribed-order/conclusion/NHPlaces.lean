import ZSChange
import NVLevel
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! The arithmetic and natural sides use two presentations of the
places of ℚ. Identify the subgroups inside the same global H¹. -/
noncomputable section
open TauCeti TauCeti.GlobalNumberFields WeierstrassCurve TauCeti.ContCohomology
open NumberField IsDedekindDomain
open scoped NumberField
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
local instance (p : ℕ) [Fact p.Prime] : Algebra ℚ ℚ_[p] := DivisionRing.toRatAlgebra
namespace FourSelmer.Completions
open Pick Tier

set_option maxHeartbeats 160000
variable (W : WeierstrassCurve ℚ) (τ : QFinPlaces) (σ : QRealPlace)
local notation "s" => (fun _ : Unit => σ)

abbrev IntegralPlace := HeightOneSpectrum (𝓞 ℚ)
abbrev FiniteEmb := (v : IntegralPlace) →
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ)
abbrev InfiniteEmb := (w : InfinitePlace ℚ) →
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure w.Completion

def combine (a : FiniteEmb) (b : InfiniteEmb) :
    ∀ v : TauCeti.GlobalNumberFields.Place ℚ,
    SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion
  | .inl v => a v
  | .inr v => b v

variable (x : H1 (AbsoluteGaloisGroup ℚ) W.PointCoeff)

/-- A place condition with both embeddings of separable closures suppressed. -/
def vanishes (K : Type) [Field K] [Algebra ℚ K] : Prop :=
  let i : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K := IsSepClosed.lift
  W.pointRes i x = 0

theorem aligned {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (f : K ≃ₐ[ℚ] L) : vanishes W x K ↔ vanishes W x L :=
  Split.local_equiv W _ _ f x

theorem project {ι : Type} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)]
    (a : ∀ i : ι, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (K i)) :
    x ∈ W.shafarevichTateGroup a ↔ ∀ i, vanishes W x (K i) := by
  let b : ∀ i : ι, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (K i) := fun _ => IsSepClosed.lift
  rw [W.shafarevichTateGroup_eq_shafarevichTateGroup a b]
  exact W.mem_shafarevichTateGroup_iff b

theorem separate (a : FiniteEmb) (b : InfiniteEmb) : W.sha = localSha W a b := by
  ext x
  rw [W.sha_eq_shafarevichTateGroup (combine a b),localSha,AddSubgroup.mem_inf,
    project W x (combine a b),project W x a,project W x b]
  constructor
  · exact fun h => ⟨fun v => h (.inl v),fun v => h (.inr v)⟩
  · rintro ⟨u,v⟩ (p|w)
    · exact u p
    · exact v w

theorem padic (x : H1 (AbsoluteGaloisGroup ℚ) W.PointCoeff)
    (p : Nat.Primes) :
    vanishes W x (((Rat.HeightOneSpectrum.primesEquiv (R:=ℤ)).symm p).adicCompletion ℚ) ↔
    vanishes W x (((Rat.HeightOneSpectrum.primesEquiv (R:=𝓞 ℚ)).symm p).adicCompletion ℚ) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact (aligned W x (Padic.adicCompletionEquiv ℤ p).symm.toAlgEquiv).trans
    (aligned W x (Padic.adicCompletionEquiv (𝓞 ℚ) p).toAlgEquiv)

theorem nonarch (a : FiniteEmb) :
    W.shafarevichTateGroup τ = W.shafarevichTateGroup a := by
  ext x
  rw [project W x τ,project W x a]
  let e := Rat.HeightOneSpectrum.primesEquiv (R:=ℤ)
  let f := Rat.HeightOneSpectrum.primesEquiv (R:=𝓞 ℚ)
  constructor
  · intro h v
    obtain ⟨p,rfl⟩ := f.symm.surjective v
    exact (padic W x p).mp (h _)
  intro h v
  obtain ⟨p,rfl⟩ := e.symm.surjective v
  exact (padic W x p).mpr (h _)

theorem real (x : H1 (AbsoluteGaloisGroup ℚ) W.PointCoeff)
    (v : InfinitePlace ℚ) : vanishes W x ℝ ↔ vanishes W x v.Completion := by
  let f := InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)
  exact aligned W x f.symm.toRatAlgEquiv

theorem arch (b : InfiniteEmb) :
    W.shafarevichTateGroup s = W.shafarevichTateGroup b := by
  ext x
  rw [project W x s,project W x b]
  exact ⟨fun h v => (real W x v).mp (h ()),fun h _ =>
    (real W x (Classical.arbitrary (InfinitePlace ℚ))).mpr (h _)⟩

theorem sha : localSha W τ s = W.sha := by
  let a : FiniteEmb := fun _ => IsSepClosed.lift
  let b : InfiniteEmb := fun _ => IsSepClosed.lift
  rw [separate W a b,localSha,localSha,nonarch W τ a,arch W σ b]

theorem selmer (n : ℕ) : sel W τ s n = Tower.S W n := by
  rw [Tier.sel_eq,Completions.sha]

#print axioms FourSelmer.Completions.sha
#print axioms selmer
end FourSelmer.Completions
