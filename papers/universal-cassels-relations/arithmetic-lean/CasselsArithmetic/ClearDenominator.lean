module

public import CasselsArithmetic.InertGenerators
public import TauCeti.NumberTheory.LocalField.Padic

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ValuativeRel Filter

/-- Primes outside the finite support of a nonzero integer. -/
theorem eventually_prime_away (m : ℤ) (hm : m ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ¬(p.val : ℤ) ∣ m := by
  apply eventually_cofinite.mpr
  apply ((Set.finite_Iic m.natAbs).preimage
    (Subtype.val_injective (p := Nat.Prime)).injOn).subset
  intro q h
  have hd := Int.natAbs_dvd_natAbs.mpr (not_not.mp h)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (by simpa using hd)

def Cleared {A : Type} [Field A] (p : ℕ) (x : A) : Prop :=
  ∃ n : ℤ, ¬(p : ℤ) ∣ n ∧ _root_.IsIntegral ℤ (n • x)

/-- A single denominator works for all local realizations. -/
theorem eventually_cleared {A : Type} [Field A] [Algebra ℚ A] [Algebra.IsAlgebraic ℚ A]
    (x : A) : ∀ᶠ p : Nat.Primes in cofinite, Cleared p.val x := by
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨n,hn,e⟩ := hx.exists_integral_multiple
  exact (eventually_prime_away n hn).mono fun _ h => ⟨n,h,e⟩

theorem Cleared.localize {p : ℕ} [Fact p.Prime] {A B M : Type}
    [Field A] [Field B] [Field M] [Algebra 𝒪[ℚ_[p]] M]
    {x : A} {y : M} (h : Cleared p x) (i : A →ₐ[ℤ] B) (j : M →ₐ[ℤ] B) (e : j y = i x) :
    _root_.IsIntegral 𝒪[ℚ_[p]] y := by
  obtain ⟨n,hn,hx⟩ := h
  have hy : _root_.IsIntegral ℤ (n • y) := by
    rw [← isIntegral_algHom_iff j j.injective, map_zsmul, e, ← map_zsmul]
    exact hx.map i
  obtain ⟨a,ha⟩ := (Padic.isUnit_intCast_integerRing hn).exists_left_inv
  have f : algebraMap 𝒪[ℚ_[p]] M a * (n • y) = y := by
    rw [zsmul_eq_mul, ← map_intCast (algebraMap 𝒪[ℚ_[p]] M), ← mul_assoc,
      ← map_mul,ha,map_one,one_mul]
  exact f ▸ (isIntegral_algebraMap (x := a)).mul hy.tower_top

theorem padic_residue_ne_zero {p m : ℕ} [Fact p.Prime] (h : ¬ p ∣ m) :
    (m : 𝓀[ℚ_[p]]) ≠ 0 := by
  have g : IsUnit (m : 𝒪[ℚ_[p]]) := by
    have u := Padic.isUnit_intCast_integerRing (p := p) (m := (m : ℤ))
      (by exact_mod_cast h)
    simpa only [Int.cast_natCast] using u
  simpa only [map_natCast] using (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr g

end
end CasselsRelations.Arith
