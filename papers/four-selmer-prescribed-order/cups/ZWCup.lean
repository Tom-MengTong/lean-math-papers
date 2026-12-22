import ZWBits
import CasselsArithmetic.DeltaCancel

/-! A direct equality in the Brauer group. The sign convention is
checked on the representing cocycle before applying any invariant map. -/
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open WeierstrassCurve CasselsRelations.Arith
namespace FourSelmer.Bridge
open Mixed BitHasse
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K
local notation "U" => KummerCoeff K 2
local notation "V" => X.TorsionCoeff 2
local notation "H" => Z1 G U

abbrev brauer (a b : Kˣ) := kummerBrauerClass (-1:K) (.neg_one 0 (by decide)) a b

variable {T : X.TorsionCoeff 2} {x y : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}

theorem eval_right (p : T ≠ 0) (v : V) (i : Bit) :
    code K (X.torsionCoeffWeilPairing 2 (two_unit K) v (select T i)) =
      test p v * i := by
  rcases bits i with rfl|rfl
  · simp [select]
  rw [select,ite_eq_right one_ne_zero,mul_one]
  change ResiduePair.bit X v T = _
  rw [ResiduePair.symmetric,ResiduePair.bit_test p]

set_option maxHeartbeats 750000
theorem scalar_cup (p : T ≠ 0) (fixed : ∀ g : G, g • T = T)
    (i j : H) (a b : Kˣ) (u : H1pi _ _ i = value a) (v : H1pi _ _ j = value b)
    (r : ∀ g : G, test p (x.val g) = label i g)
    (s : ∀ g : G, y.val g = select T (label j g)) :
    X.torsionWeilBrauerPairing 2 (two_unit K) (H1pi _ _ x) (H1pi _ _ y) =
      brauer a b := by
  rw [brauer,←image_cup i j u v,image,torsionWeilBrauerPairing_apply,
    torsionH1WeilPairing_eq_explicitCup11,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply,explicitCup11_mk]
  congr 3
  apply Subtype.ext
  funext ⟨g,h⟩
  change X.torsionCoeffWeilPairing 2 (two_unit K) (x.val g) (g • y.val h) =
    (code K).symm (label i g * label j h)
  have e (l : Bit) : g • select T l = select T l := by
    unfold select;split
    · exact smul_zero _
    exact fixed g
  apply (code K).injective
  rw [s,e,eval_right p,r,AddEquiv.apply_symm_apply]

theorem from_values (p : T ≠ 0) (fixed : ∀ g : G, g • T = T)
    (a b : Kˣ)
    (r : ∀ g : G, Sees (K:=K) g (algebraMap K L a) (test p (x.val g)))
    {B : CharBit K} (s : ∀ g : G, y.val g = select T (B.bit g))
    (v : ∀ g : G, Sees (K:=K) g (algebraMap K L b) (B.bit g)) :
    X.torsionWeilBrauerPairing 2 (two_unit K) (H1pi _ _ x) (H1pi _ _ y) =
      brauer a b := by
  obtain ⟨i,w,k⟩ := scalar_unique r
  obtain ⟨j,z,l⟩ := scalar_unique v
  exact scalar_cup p fixed i j a b w z (fun g => (k g).symm) (fun g => by rw [l,s])

#print axioms scalar_cup
#print axioms from_values
end FourSelmer.Bridge
