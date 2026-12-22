import ZTGrid
import ZTSizes
import ZTDyadic

/-! A split plane has local Kummer quotient size at most two at infinity,
at most four at odd primes, and at most eight at two. The argument at
two uses the index of actual multiplication on the local elliptic curve. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Patch
open Plane
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

theorem quot_bound {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {V : WeierstrassCurve K} [V.IsElliptic] (D : Flat V) {s : ℕ} (p : 0 < s)
    (a : Nat.card (ScalarH K) = s)
    (b : 0 < (nsmulAddMonoidHom (α := V.toAffine.Point) 2).range.index →
      s ≤ (nsmulAddMonoidHom (α := V.toAffine.Point) 2).range.index) :
    let H := (V.kummerMap 2 (two_unit K)).range
    Finite (Coh V 2 ⧸ H) ∧ Nat.card (Coh V 2 ⧸ H) ≤ s := by
  let H := (V.kummerMap 2 (two_unit K)).range
  have h : Nat.card (Coh V 2 ⧸ H) * Nat.card H = s*s := by
    rw [← H.index_eq_card,H.index_mul_card,D.card,a,pow_two]
  have e : (nsmulAddMonoidHom (α := V.toAffine.Point) 2).range.index = Nat.card H := by
    rw [← V.ker_kummerMap 2 (two_unit K),AddSubgroup.index_ker]
  have nz := (mul_pos p p).ne'
  have r : s ≤ Nat.card H := by
    rw [←e]
    apply b
    rw [e]
    exact Nat.pos_of_ne_zero fun t => nz (by rw [←h,t,mul_zero])
  exact ⟨Nat.finite_of_card_ne_zero (fun t => nz (by rw [←h,t,zero_mul])),
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ r).trans h.le) p⟩

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]
theorem bound_real (D : Flat (W⁄ℝ)) :
    Finite (Coh (W⁄ℝ) 2 ⧸ (ordMap W ℝ).range) ∧
    Nat.card (Coh (W⁄ℝ) 2 ⧸ (ordMap W ℝ).range) ≤ 2 := by
  apply quot_bound D (by decide) real_count
  intro _
  have h := (W⁄ℝ).mul_index_range_nsmul_eq_natCard_torsionBy (n:=2) (by decide)
  have k : 2 * (nsmulAddMonoidHom (α := (W⁄ℝ).toAffine.Point) 2).range.index = 4 :=
    h.trans D.four
  omega

theorem bound_padic (p : ℕ) [hp : Fact p.Prime] (D : Flat (W⁄ℚ_[p])) :
    Finite (Coh (W⁄ℚ_[p]) 2 ⧸ (ordMap W ℚ_[p]).range) ∧
    Nat.card (Coh (W⁄ℚ_[p]) 2 ⧸ (ordMap W ℚ_[p]).range) ≤ if p = 2 then 8 else 4 := by
  apply quot_bound D (by split <;> decide) (unit_count p)
  intro h
  split
  · subst p
    exact dyadic_index W D.four h
  rename_i t
  have e : ¬p ∣ 2 := (Nat.prime_dvd_prime_iff_eq hp.out (by decide)).not.mpr t
  rw [padic_index W _ e,D.four]

#print axioms quot_bound
#print axioms bound_real
#print axioms bound_padic
end FourSelmer.Patch
