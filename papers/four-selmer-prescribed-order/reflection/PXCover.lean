import PXUnits
import ZTDetect
import ZTCover
import ZTGood
import CasselsArithmetic.NormData

/-! For all sufficiently large finite sets of primes we can read every
actual Selmer element in two diagonal squareclasses, and distinguish it
there. This uses finiteness of the group, not a height bound for representatives. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical Filter TauCeti
namespace FourSelmer.Signed
open Patch Plane

theorem away_int (z : ℤ) (n : z ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ [Fact p.val.Prime], ‖(z:ℚ_[p.val])‖ = 1 := by
  filter_upwards [eventually_prime_away z n] with p h
  intro h'
  apply int_norm
  apply (p.property.coprime_iff_not_dvd).mpr
  intro e
  exact h (Int.natAbs_dvd_natAbs.mp (by simpa using e))

theorem almost_unit (a : ℚˣ) :
    ∀ᶠ p : Nat.Primes in cofinite, unitAt p a := by
  have n : a.val.num ≠ 0 := by simp
  filter_upwards [away_int a.val.num n,
    away_int a.val.den (by exact_mod_cast a.val.den_ne_zero)] with p i j
  let _ : Fact p.val.Prime := ⟨p.property⟩
  change ‖algebraMap ℚ ℚ_[p.val] a.val‖ = 1
  conv_lhs => rw [← Rat.num_div_den a.val]
  rw [map_div₀,map_intCast,map_natCast,norm_div,i,← Int.cast_natCast,j,div_one]

theorem big {R : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, R p) :
    ∀ᶠ P : Finset Nat.Primes in atTop, ∀ p, p ∉ P → R p := by
  have v := eventually_cofinite.mp h
  filter_upwards [eventually_ge_atTop v.toFinset] with P i
  exact fun p e => by_contra (fun k => e (i (v.mem_toFinset.mpr k)))

theorem eventually_supported (a : ℚˣ) :
    ∀ᶠ P : Finset Nat.Primes in atTop, supported P a :=
  big (almost_unit a)

theorem eventually_class (x : ScalarH ℚ) :
    ∀ᶠ P : Finset Nat.Primes in atTop, ∃ a : ℚˣ, supported P a ∧ x = value a := by
  obtain ⟨u,_,_,_,e⟩ := class_normal x
  filter_upwards [eventually_supported u] with P h
  exact ⟨_,h,e⟩

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] (D : Flat W) (ρ : Places)
local notation "A" => W.selmerGroup (L:=Loc) ρ 2
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

def Covers (P : Finset Nat.Primes) : Prop :=
  Enough W ρ P ∧ (∀ p, p ∉ P → Regular W p) ∧
  ∀ x : A, ∃ a b : ℚˣ, supported P a ∧ supported P b ∧
    D.extract D.a x.val = value a ∧ D.extract D.b x.val = value b

theorem eventually_covers [Finite A] :
    ∀ᶠ P : Finset Nat.Primes in atTop, Covers D ρ P := by
  obtain ⟨S,h⟩ := enough_places D ρ
  filter_upwards [eventually_ge_atTop S,big (almost W),
    eventually_all.mpr (fun x : A => eventually_class (D.extract D.a x.val)),
    eventually_all.mpr (fun x : A => eventually_class (D.extract D.b x.val))] with P i j k l
  refine ⟨fun y a => h y (fun p m => a p (i m)),j,?_⟩
  intro x
  obtain ⟨a,ha,ea⟩ := k x
  obtain ⟨b,hb,eb⟩ := l x
  exact ⟨a,b,ha,hb,ea,eb⟩

#print axioms eventually_covers
end FourSelmer.Signed
