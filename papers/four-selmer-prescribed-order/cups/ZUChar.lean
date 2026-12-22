import ZUDiff
import ZUSees

/-! Continuous quadratic characters and continuous corrections on the
absolute Galois group. Continuity follows from the action on the
discrete module of units of the separable closure. -/
noncomputable section
open TauCeti ContCohomology Classical
namespace FourSelmer.Bridge
variable {K : Type} [Field K]
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K

theorem cont_orbit (z : L) (u : z ≠ 0) (f : L → Bit) :
    Continuous (fun g : G => f (g z)) := by
  let Z : UnitsCoeff K := Additive.ofMul (Units.mk0 z u)
  let h : UnitsCoeff K → Bit := fun x => f x.toMul.val
  exact (continuous_of_discreteTopology (f:=h)).comp
    (show Continuous (fun g : G => g • Z) from continuous_id.smul continuous_const)

theorem cont_correction (k z : L) (u : z ≠ 0) (a : CharBit K) :
    Continuous (fun g : G => correction k z (a.bit g) (g z)) := by
  let Z : UnitsCoeff K := Additive.ofMul (Units.mk0 z u)
  let h : Bit × UnitsCoeff K → Bit := fun x => correction k z x.1 x.2.toMul.val
  exact (continuous_of_discreteTopology (f:=h)).comp (a.cont.prodMk
    (show Continuous (fun g : G => g • Z) from continuous_id.smul continuous_const))

def phase (s : L) (g : G) : Bit := if g s = s then 0 else 1

theorem phase_move {s : L} (e : ∀ g : G, g (s^2) = s^2) (g : G) :
    g s = eps (phase s g)*s := by
  have i : (g s)^2 = s^2 := by rw [←map_pow,e]
  unfold phase
  split
  · next h => rw [eps_zero,one_mul,h]
  next h => rw [eps_one,neg_one_mul];exact (sq_eq_sq_iff_eq_or_eq_neg.mp i).resolve_left h

def character [CharZero K] (s : L) (n : s ≠ 0) (e : ∀ g : G, g (s^2) = s^2) :
    CharBit K where
  bit := phase s
  cont := cont_orbit s n (fun z => if z = s then 0 else 1)
  add g h := by
    apply eps_inj (K:=L)
    apply mul_right_cancel₀ n
    have t : (g*h) s = g (h s) := rfl
    have v : g (eps (phase s h)) = eps (phase s h) := by unfold eps;split <;> simp
    rw [←phase_move e,t,phase_move e h,map_mul,v,phase_move e g,eps_mul]
    ring

theorem character_eq [CharZero K] {s : L} (n : s ≠ 0) (e : ∀ g : G, g (s^2) = s^2)
    (g : G) : (character s n e).bit g = 0 ↔ g s = s := by
  simp [character,phase]

structure Controlled (a : CharBit K) (s : L) : Prop where
  nz : s ≠ 0
  act : ∀ g : AbsoluteGaloisGroup K, g s = eps (a.bit g)*s

variable [CharZero K]

theorem Controlled.fixed {s : L} {a : CharBit K} (m : Controlled a s) (g : G) :
    g s = s ↔ a.bit g = 0 := by
  rw [m.act]
  constructor
  · intro i
    exact eps_inj (mul_right_cancel₀ m.nz (i.trans (by rw [eps_zero,one_mul])))
  intro i
  rw [i,eps_zero,one_mul]

omit [CharZero K] in
theorem Controlled.read {s : L} {a : CharBit K} (m : Controlled a s) (g : G) :
    Sees (K:=K) g (s^2) (a.bit g) := ⟨s,rfl,m.act g⟩

#print axioms character
#print axioms cont_correction
end FourSelmer.Bridge
