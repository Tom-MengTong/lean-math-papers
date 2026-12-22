import ZUSign
import ZSAxes

/-! The differential of a half of a quadratic character times a fixed
two-torsion point. The carry in adding two bits contributes the second
term, even when the half itself is not Galois invariant. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Bridge
open Mixed Delta
variable {K : Type} [Field K]
local notation "G" => AbsoluteGaloisGroup K
structure CharBit (K : Type) [Field K] where
  bit : AbsoluteGaloisGroup K → Bit
  cont : Continuous bit
  add : ∀ g h, bit (g*h) = bit g + bit h

def select {A : Type} [Zero A] (p : A) (i : Bit) : A := if i = 0 then 0 else p

variable {W : WeierstrassCurve K}
local notation "V" => W.TorsionCoeff 2
local notation "M" => W.TorsionCoeff 4
local notation "S" => Z1 G V
variable (a : CharBit K) {x : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2)} {T : W.TorsionCoeff 2} (f : ∀ g : AbsoluteGaloisGroup K, x.val g = select T (a.bit g))
    {H : W.TorsionCoeff 4} (h : (2:ℕ) • H = up W T)

def raise (a : CharBit K) {x : S} {T : V} (f : ∀ g : G, x.val g = select T (a.bit g))
    {H : W.TorsionCoeff 4} (h : (2:ℕ) • H = up W T) : Raised x where
  f g := select H (a.bit g)
  cont := (continuous_of_discreteTopology (f := select H)).comp a.cont
  twice g := by rw [f,select,select];split;rw [smul_zero,map_zero];exact h

def motion (H : M) (h : (2:ℕ) • H = up W T) (fixed : ∀ g : G, g • T = T) (g : G) : V :=
  cut (g • H - H) (by
    rw [smul_sub,smul_comm (2:ℕ),h,←show up W (g • T) = g • up W T from rfl,fixed,sub_self])

theorem motion_eq (fixed : ∀ g : G, g • T = T) (g : G) :
    up W (motion H h fixed g) = g • H - H := rfl

theorem carry (fixed : ∀ g : G, g • T = T) (g t : G) :
    boundary (raise a f h) g t =
      select (motion H h fixed g + select T (a.bit g)) (a.bit t) := by
  apply inj W
  rw [FourLift.boundary_eq]
  change g • select H (a.bit t) - select H (a.bit (g*t)) + select H (a.bit g) = _
  rw [a.add]
  rcases bits (a.bit g) with v|v <;> rcases bits (a.bit t) with w|w <;>
    simp only [v,w,select,ite_true,one_ne_zero,ite_false,zero_add,add_zero,
      show (1:Bit)+1=0 by decide,smul_zero,map_zero,map_add,motion_eq,sub_zero,zero_sub]
  · simp
  rw [←h,two_smul]
  abel

theorem carry_test (fixed : ∀ g : G, g • T = T) (l : V →+ Bit) (t : l T = 1)
    (g u : G) : l (boundary (raise a f h) g u) =
      (a.bit g + l (motion H h fixed g)) * a.bit u := by
  rw [carry a f h fixed]
  rcases bits (a.bit g) with v|v <;> rcases bits (a.bit u) with w|w <;>
    simp [v,w,select,t,add_comm]

#print axioms carry_test
end FourSelmer.Bridge
