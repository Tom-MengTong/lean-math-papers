import ZTRange
import ZTChange
import ZTTable
import ZTSigns

/-! Including the dyadic factor and the real factor exactly fills the
budget of the two lists of signed products. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Patch
open Plane

theorem charge (P : Finset Nat.Primes) (f : Nat.Primes → ℕ)
    (h : ∀ p, f p ≤ if p.val = 2 then 8 else 4) :
    ∏ p ∈ P, f p ≤ 2 * 4 ^ P.card := by
  let q : Nat.Primes := ⟨2,by decide⟩
  have r (S : Finset Nat.Primes) (i : q ∉ S) : ∏ p ∈ S, f p ≤ 4^S.card := by
    rw [← Finset.prod_const (s:=S)]
    apply Finset.prod_le_prod
    intro p t
    have n : p.val ≠ 2 := fun e => i ((show p = q from Subtype.ext e) ▸ t)
    simpa only [ite_eq_right n] using h p
  by_cases a : q ∈ P
  · rw [←Finset.mul_prod_erase P f a, ←Finset.card_erase_add_one a, pow_succ',←mul_assoc]
    exact Nat.mul_le_mul (h q) (r _ (Finset.notMem_erase _ _))
  exact (r P a).trans (by omega)

variable {X : WeierstrassCurve ℚ} [X.IsElliptic] (D : Flat X)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

include D in
theorem at_real : Finite (Slot X .real) ∧ Nat.card (Slot X .real) ≤ 2 :=
  bound_real X (base (chosenPlaces .real) D)

include D in
theorem at_finite (p : Nat.Primes) :
    Finite (Slot X (fp p)) ∧ Nat.card (Slot X (fp p)) ≤ if p.val = 2 then 8 else 4 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact bound_padic X p.val (base (chosenPlaces (fp p)) D)

include D in
theorem table_bound (P : Finset Nat.Primes) :
    Finite (Table X P) ∧ Nat.card (Table X P) ≤ Nat.card (Seeds P) := by
  let _ : Finite (Slot X .real) := (at_real D).1
  let _ (p : ↥P) : Finite (Slot X (fp p.val)) := (at_finite D p.val).1
  unfold Table
  refine ⟨inferInstance,?_⟩
  let f (p : Nat.Primes) := Nat.card (Slot X (fp p))
  have a := charge P f (fun p => (at_finite D p).2)
  rw [← Finset.prod_attach] at a
  rw [Nat.card_prod,Nat.card_pi,pool_count,pow_succ']
  exact (Nat.mul_le_mul (at_real D).2 a).trans_eq (mul_assoc 2 2 _).symm

#print axioms charge
#print axioms table_bound
end FourSelmer.Patch
