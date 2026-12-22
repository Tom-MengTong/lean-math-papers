import NBPrimary
import NXFamily

/-! The inequalities apply to N = E[2^∞], not just E[4].
The operators below are the restrictions of the Galois action
on geometric points. -/
open TauCeti WeierstrassCurve FourSelmer.Twist
noncomputable section
namespace FourSelmer.Favored

variable (W : WeierstrassCurve ℚ)

def galois (σ : AbsoluteGaloisGroup ℚ) :=
  DistribSMul.toAddMonoidHom W.PointCoeff σ

abbrev N := primary W.PointCoeff
abbrev rho := restrict (galois W)
variable [W.IsElliptic]

lemma points (h : Good W) : Action (galois W) where
  half x := (W.kummerShortExact 2 (Tower.unit ℚ 2)).proj_surjective x
  size := W.natCard_torsionCoeff (Tower.unit ℚ 2)
  split σ x t := (split_iff W).mpr h.full x (two_iff.mp t) σ

lemma acts (h : Good W) : Action (rho W) := two_primary (points W h)
omit [W.IsElliptic] in
lemma nolines (h : Good W) : NoFour (rho W) := line_primary
  (A:=galois W) ((noLine_iff W).mpr h.cyclic)

variable {T : AddSubgroup (N W)}

theorem tamagawa (h : Good W) (i : T ≤ two (N W)) (P : Finset ℕ)
    (D : ℕ → Set (AbsoluteGaloisGroup ℚ)) : ratio (acts W h) i P D ≤ 1 :=
  favored _ _ _ _

theorem parity (h : Good W) (J : Set (AbsoluteGaloisGroup ℚ)) :
    Nat.card (Hzero (rho W) J) = 2 ^ (2:ℕ) :=
  all_fixed (acts W h) J

theorem classify (h : Good W) (i : T ≤ two (N W))
    (J : AbsoluteGaloisGroup ℚ → Set (AbsoluteGaloisGroup ℚ)) (j : ∀ σ, σ ∈ J σ)
    (e : ∀ σ, Nat.card (Hzero (onQuotient (acts W h) i) (J σ)) =
      Nat.card (Hzero (rho W) (J σ))) : T = ⊥ ∨ T = two (N W) :=
  uncofavored _ (nolines W h) i J j e

#print axioms tamagawa
#print axioms classify
#print axioms parity
end FourSelmer.Favored
