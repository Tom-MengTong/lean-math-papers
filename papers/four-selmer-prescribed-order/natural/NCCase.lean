import NCCommute
import NBRun

/-! Checks for Smith II Case 2.13. The identification of the
elliptic input with Smith's polarized twistable module is retained
with the external citations (Smith I, Examples 4.4 and 4.13). -/
open TauCeti TauCeti.ContCohomology WeierstrassCurve
open FourSelmer.Favored FourSelmer.Twist FourSelmer.Character
open FourSelmer.Walk FourSelmer.Sieve
open scoped Classical
noncomputable section
namespace FourSelmer.Fixed
variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

def Fav (h : Good W) (B : ℕ) (χ : X ℚ) : Prop :=
  ∀ {T : AddSubgroup (N W)} (i : T ≤ two (N W)),
    ratio (acts W h) i (Character.support B χ) decomposition ≤ 1

def selected (h : Good W) (B : ℕ) (l : Tuple B) (Y : ℕ) :=
  (fibre B l Y).filter (Fav W h B)

theorem same (h : Good W) (B : ℕ) (l : Tuple B) :
    selected W h B l = fibre B l := by
  funext Y
  ext x
  rw [selected,Finset.mem_filter]
  exact and_iff_left (fun i => all_favored W h i B x)

structure Checks (h : Good W) : Prop where
  every : ∀ B χ, Fav W h B χ
  only : ∀ {T : AddSubgroup (N W)} (i : T ≤ two (N W)),
    (∀ σ, Nat.card (Hzero (onQuotient (acts W h) i) (closed σ : Set _)) =
      Nat.card (Hzero (rho W) (closed σ : Set _))) → T = ⊥ ∨ T = two (N W)
  cyclic : ∀ x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff 2),
    (∀ σ, explicitRes1 _ _ (closed σ) x = 0) → x = 0
  scalar : ∀ f : W.TorsionCoeff 2 ≃+ W.TorsionCoeff 2,
    Boundary.Commutes W h f.toAddMonoidHom → ∀ x, f x = x
  even : ∀ σ, Nat.card (Hzero (rho W) (closed σ : Set _)) = 2 ^ (2:ℕ)

theorem checked (h : Good W) : Checks W h where
  every B χ _ i := all_favored W h i B χ
  only i := uncofavored_on_curve W h i
  cyclic := universal W h
  scalar := Boundary.identity_only W h
  even σ := parity W h (closed σ)

def FavoredLaw (h : Good W) (B : ℕ) (c : ℝ) : Prop :=
  ∀ t : Tuple B, (∃ χ, tuple B χ = t) →
    ∃ b : Bool, OnCell (selected W h B t) (Character.profile W) b.toNat c

theorem remove_filter (h : Good W) (B : ℕ) (c : ℝ) :
    FavoredLaw W h B c ↔ Second B (Character.profile W) c := by
  unfold FavoredLaw Second
  simp only [same]

#print axioms checked
#print axioms remove_filter
end FourSelmer.Fixed
