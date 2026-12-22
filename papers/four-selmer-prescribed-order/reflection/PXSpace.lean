import PXSymbol
import PXIntersection
import ZTTable

/-! The product of local square-class spaces and its perfect symmetric
pairing. The real and dyadic places are both present. -/
noncomputable section
open TauCeti CasselsRelations.Arith FourSelmer.Flip Module LinearMap
namespace FourSelmer.Signed
open Patch

abbrev Site (P : Finset Nat.Primes) := Option ↥P
variable {P : Finset Nat.Primes}

def spot : Site P → CasselsRelations.Arith.Place
  | none => .real
  | some q => fp q.val

abbrev SC (v : CasselsRelations.Arith.Place) := ScalarH (Loc v)
abbrev Box (P : Finset Nat.Primes) := (i : Site P) → SC (spot i)

theorem finite_add (p : ℕ) [Fact p.Prime] (x y z : ScalarH ℚ_[p]) :
    pairBit (x+y) z = pairBit x z + pairBit y z := pair_pad x y z

theorem finite_sep (p : ℕ) [Fact p.Prime] (x : ScalarH ℚ_[p])
    (h : ∀ y, pairBit x y = 0) : x = 0 := sep_pad x h

theorem add_at (v : CasselsRelations.Arith.Place) (x y z : SC v) :
    pairBit (x+y) z = pairBit x z + pairBit y z := by
  cases v with
  | real => exact pair_real x y z
  | finite p hp =>
    let _ : Fact p.Prime := ⟨hp⟩
    exact finite_add p x y z

theorem sep_at (v : CasselsRelations.Arith.Place) (x : SC v)
    (h : ∀ y, pairBit x y = 0) : x = 0 := by
  cases v with
  | real =>
    rcases real_alt x with t|t
    · exact t
    exfalso
    apply real_neg
    exact t ▸ h x
  | finite p hp =>
    let _ : Fact p.Prime := ⟨hp⟩
    exact finite_sep p x h

def pairing (x y : Box P) := ∑ i, pairBit (x i) (y i)

theorem swap (x y : Box P) : pairing x y = pairing y x :=
  Finset.sum_congr rfl (fun _ _ => pair_comm _ _)

theorem add_l (x y z : Box P) : pairing (x+y) z = pairing x z + pairing y z := by
  simp only [pairing, Pi.add_apply, add_at, Finset.sum_add_distrib]

def dual (x : Box P) : Box P →ₗ[F] F :=
  (AddMonoidHom.mk' (pairing x) (by
    intro y z
    rw [swap,add_l,swap y,swap z])).toZModLinearMap 2

def form (P : Finset Nat.Primes) : LinearMap.BilinForm F (Box P) :=
  (AddMonoidHom.mk' (dual (P:=P)) (by
    intro x y
    exact LinearMap.ext (fun z => add_l x y z))).toZModLinearMap 2

lemma form_apply (x y : Box P) : form P x y = ∑ i, pairBit (x i) (y i) := rfl

lemma symm (P : Finset Nat.Primes) : (form P).IsSymm := ⟨fun x y => swap x y⟩

theorem sep_l (P : Finset Nat.Primes) (x : Box P) (hx : ∀ y, form P x y = 0) : x = 0 := by
  classical
  funext i
  apply sep_at (spot i)
  intro y
  have z : form P x (Pi.single i y) = 0 := hx _
  rw [form_apply,Finset.sum_eq_single i] at z
  · rwa [Pi.single_eq_same] at z
  · intro j _ n
    rw [Pi.single_eq_of_ne n,pair_comm,pair_zero]
  · simp
theorem sep (P : Finset Nat.Primes) : (form P).Nondegenerate :=
  ⟨sep_l P, fun y h => sep_l P y (fun x => ((symm P).eq y x).trans (h x))⟩

#print axioms sep
end FourSelmer.Signed
