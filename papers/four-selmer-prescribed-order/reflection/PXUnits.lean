import PXDiag

/-! The rational S-units map to an isotropic subspace, with both signs. -/
noncomputable section
open Module LinearMap TauCeti CasselsRelations.Arith FourSelmer.Flip
namespace FourSelmer.Signed
open Patch

theorem units_zero {p : ℕ} [Fact p.Prime] (o : p ≠ 2)
    (a b : (ℚ_[p])ˣ) (i : ‖a.val‖ = 1) (j : ‖b.val‖ = 1) :
    pairBit (value a) (value b) = 0 := by
  rw [read_zero]
  have t := Place.atm_units o i j
  have x : a.val ≠ 0 := by intro h; rw [h,norm_zero] at i;exact zero_ne_one i
  have y : b.val ≠ 0 := by intro h; rw [h,norm_zero] at j;exact zero_ne_one j
  rw [Place.H_nonzero x y,
    show Units.mk0 a.val x = a from Units.ext rfl,
    show Units.mk0 b.val y = b from Units.ext rfl] at t
  apply Units.ext
  apply Int.cast_injective (α:=ℂ)
  rw [Units.val_one,Int.cast_one]
  exact t

theorem isotropic {P : Finset Nat.Primes} (ht : twoPrime ∈ P) :
    diag P ≤ (form P).orthogonal (diag P) := by
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_diag.mp hy
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_diag.mp hx
  apply product
  intro p e
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact units_zero (two_away ht p e) (inc ℚ_[p.val] a) (inc ℚ_[p.val] b)
    (ha p e) (hb p e)

#print axioms isotropic
end FourSelmer.Signed
