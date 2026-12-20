module

public import CasselsArithmetic.RationalInvariant
public import CasselsArithmetic.GlobalCup

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open TauCeti.ClassFieldTheory
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

section
variable {S : Type} [AddCommGroup S] (y : S) (f : Nat.Primes → (S →+ ZMod 2))

/-- Evaluation commutes with this sum under the same support hypothesis
as the definition of the right testing subgroup. -/
theorem eval_finsum (s : Function.HasFiniteSupport f) :
    (∑ᶠ p, f p) y = ∑ᶠ p, f p y :=
  map_finsum (AddMonoidHom.eval y) s

end

variable (a : rawKernel ψ) (y : ψ.dual.selmerGroup (L := Loc) τ)

theorem read_diagonal (p : Nat.Primes) :
    brBaseChange ℚ (Loc (.finite p.val p.property)) (globalCup ψ τ d a y) = 0 ↔
      tateTerms ψ τ d (diagonal ψ τ a) p y = 0 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact cup_at_prime ψ τ d a y p.val

/-- Finite support for each diagonal test on each fixed Selmer class. -/
theorem diagonal_support :
    Function.HasFiniteSupport (fun p => tateTerms ψ τ d (diagonal ψ τ a) p y) := by
  let x := globalCup ψ τ d a y
  refine ((hasFiniteSupport_finiteInvAt ℚ x).image primeIndex).subset ?_
  intro p hp
  obtain ⟨v,rfl⟩ := primeIndex.surjective p
  exact ⟨v,mt ((finite_inv_split x v).trans (read_diagonal ψ τ d a y _)).mp hp,rfl⟩

theorem diagonal_sum (r : Function.Surjective (ψ.baseChange ℝ).kummerMap) :
    ∑ᶠ p, tateTerms ψ τ d (diagonal ψ τ a) p y = 0 :=
  binary_reciprocity _ (globalCup_two ψ τ d a y) (cup_at_real ψ τ d a y r) _
    (diagonal_support ψ τ d a y) (read_diagonal ψ τ d a y)

/-- Every dual Selmer class annihilates the summable diagonal. -/
theorem right_of_real (r : Function.Surjective (ψ.baseChange ℝ).kummerMap) :
    tateRight ψ τ d = ⊤ := by
  apply top_unique
  intro y _ a s
  exact (eval_finsum y (tateTerms ψ τ d (diagonal ψ τ a)) s).trans
    (diagonal_sum ψ τ d a y r)

/-- No real-place assumption remains on the isogenies of the paper. -/
theorem Good.tateRight_eq_top {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic]
    [(model (coeffA r D) (coeffB r D)).IsElliptic] (h : Good r D)
    (φ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
    (e : φ.degree = 2) (σ : Places) : tateRight φ σ e = ⊤ :=
  right_of_real φ σ e (real_full h φ e)

end
end CasselsRelations.Arith
