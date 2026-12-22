import CasselsArithmetic.MixedPlane
import CasselsArithmetic.BitHasseLocal
import CasselsArithmetic.FourLiftPoint
import CasselsArithmetic.FourLiftLocal
import CasselsArithmetic.AbsolutePair

/-! Global cochain lifts on a split elliptic curve over Q. There is no
local Kummer requirement on the resulting global level-four cocycle. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FourSelmer.Split
open Delta Mixed BitHasse CasselsRelations.Primes CasselsRelations.Frame
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "H" => Z1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)

theorem label_bot (s : G) : BitHasse.label (0:H) s = 0 :=
  (label_zero _ _).mpr rfl

/-- A split plane needs just the injectivity of Brauer localization, twice. -/
theorem bottom (τ : Places) : Supplies τ 0 := by
  intro c k s
  have h := hasse k τ (fun v => s v (fun _ => label_bot _))
  refine ⟨0, ((image_zero k).mpr h).trans ((image_zero _).mpr ?_).symm⟩
  exact ⟨fun _ => 0, continuous_const, fun g h => by simp [cupChain,label_bot]⟩

variable {X : WeierstrassCurve ℚ} [X.IsElliptic]
local notation "V" => X.TorsionCoeff 2

/-- Two distinct nonzero fixed geometric two-torsion points. -/
structure Basis (X : WeierstrassCurve ℚ) where
  p : X.TorsionCoeff 2
  q : X.TorsionCoeff 2
  hp : p ≠ 0
  hq : q ≠ 0
  neq : p ≠ q
  fp : ∀ s : G, s • p = p
  fq : ∀ s : G, s • q = q

namespace Basis
variable (B : Basis X)

local notation "α" => test B.hp
local notation "β" => test B.hq

theorem sep (v w : V) (u₁ : α v = α w) (u₂ : β v = β w) : v = w := by
  have a : α (v-w) = 0 := by rw [map_sub,u₁,sub_self]
  have b : β (v-w) = 0 := by rw [map_sub,u₂,sub_self]
  apply sub_eq_zero.mp
  exact ((test_ker _ _).mp a).resolve_right fun z =>
    B.neq (z.symm.trans (((test_ker _ _).mp b).resolve_left (by rw [z]; exact B.hp)))

theorem onto (i j : ZMod 2) : ∃ v : V, α v = i ∧ β v = j := by
  have t := test_ne B.hq B.hp B.neq
  have k := test_ne B.hp B.hq B.neq.symm
  have y := (test_ker B.hp _).mpr (Or.inr rfl)
  have z := (test_ker B.hq _).mpr (Or.inr rfl)
  rcases binary i with rfl|rfl <;> rcases binary j with rfl|rfl
  · exact ⟨0,map_zero _,map_zero _⟩
  · exact ⟨B.p,y,t⟩
  · exact ⟨B.q,k,z⟩
  exact ⟨B.p+B.q,by rw [map_add,y,k,zero_add],by rw [map_add,t,z,add_zero]⟩

include B in
theorem fixed (s : G) (v : V) : s • v = v := by
  have h := Twist.span_four (X.natCard_torsionCoeff (two_unit ℚ))
    (two_zero _) B.hp B.hq B.neq v
  rcases h with rfl|rfl|rfl|rfl <;> simp only [smul_zero,smul_add,B.fp,B.fq]

def coordinates : Axes (X.TorsionCoeff 2) 0 where
  a := test B.hp
  b := test B.hq
  onto := B.onto
  one := B.sep
  move_a s v := by rw [B.fixed]
  move_b s v := by rw [B.fixed,label_bot,zero_mul,add_zero]

include B in
theorem complete (τ : Places) : Absolute.Complete X τ := by
  intro x z e
  obtain ⟨f⟩ := FourLift.raise z
  have p : ∀ v, BitHasse.At τ (FourLift.obstruction f) v := by
    intro v
    obtain ⟨a,_⟩ := FourLift.local_lift τ x e v
    exact FourLift.local_exact f τ v a
  obtain ⟨d,c,w⟩ := exact_plane B.coordinates (FourLift.obstruction f) τ (bottom τ) p
  exact FourLift.adjust f d c w

#print axioms complete
end Basis
end FourSelmer.Split
