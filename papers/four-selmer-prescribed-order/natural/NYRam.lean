import NYKummer
import NYTuple
import TauCeti.NumberTheory.LocalField.Unramified.Kummer
import TauCeti.NumberTheory.LocalField.Padic

/-! The primes in Smith's height are detected by restriction to
inertia in local Galois cohomology. -/
open TauCeti TauCeti.ContCohomology ValuativeRel FourSelmer.Sieve
noncomputable section
namespace FourSelmer.Character
variable {B : ℕ}

def Ramified (p : ℕ) [Fact p.Prime] (χ : X ℚ) : Prop :=
  explicitRes1 (AbsoluteGaloisGroup ℚ_[p]) (KummerCoeff ℚ_[p] 2)
    ((inertiaSubgroup ℚ_[p]).map (absoluteGaloisGroupRestrictEquiv ℚ_[p]).toMonoidHom)
    (loc ℚ_[p] χ) ≠ 0

theorem residue_char (p : ℕ) [hp : Fact p.Prime] : ringChar 𝓀[ℚ_[p]] = p := by
  let e : 𝓀[ℚ_[p]] ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv (_root_.Padic.integerRingEquiv p)).trans
      PadicInt.residueField
  exact ringChar.eq_iff.mpr (e.toRingHom.charP e.injective p)

lemma inertia_iff (p : ℕ) [hp : Fact p.Prime] (g : p≠2)
    {d : ℤ} (h : Squarefree d) :
    Ramified p (ofInt ℚ h.ne_zero) ↔ p ∣ d.natAbs := by
  have w : ¬ ringChar 𝓀[ℚ_[p]] ∣ 2 := by
    rw [residue_char,Nat.dvd_prime Nat.prime_two]
    exact not_or.mpr ⟨hp.out.ne_one,g⟩
  have v := Int.squarefree_natAbs.mpr h
  have l := (Nat.squarefree_iff_factorization_le_one v.ne_zero).mp v p
  rw [Ramified,loc_int,ofInt,cls,Ne,explicitRes1_kummerMap_eq_zero_iff _ _ w,
    _root_.Padic.toAdd_normalizedValuation_eq_valuation]
  change (¬ ((2:ℕ):ℤ) ∣ _root_.Padic.valuation (d:ℚ_[p])) ↔ _
  rw [_root_.Padic.valuation_intCast,padicValInt,←Nat.factorization_def d.natAbs hp.out,
    fact_iff v.ne_zero hp.out]
  omega

def NewPrime (B : ℕ) (χ : X ℚ) (p : ℕ) : Prop :=
  ∃ h : p.Prime, ¬ p ∣ B ∧ @Ramified p ⟨h⟩ χ

def support (B : ℕ) (χ : X ℚ) : Finset ℕ :=
  ((equiv.symm χ).val.natAbs / (equiv.symm χ).val.natAbs.gcd B).primeFactors

lemma support_rep (B : ℕ) (s : Rep) :
    support B (equiv s) = (s.val.natAbs / s.val.natAbs.gcd B).primeFactors := by
  rw [support,Equiv.symm_apply_apply]

theorem mem_support (L : Level B) (χ : X ℚ) (p : ℕ) :
    p ∈ support B χ ↔ NewPrime B χ p := by
  obtain ⟨s,rfl⟩ := equiv.surjective χ
  have z := Int.squarefree_natAbs.mpr s.property
  rw [support_rep,Nat.primeFactors_div_gcd z L.pos.ne',Finset.mem_sdiff,
    Nat.mem_primeFactors,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨h,k,_⟩,g⟩
    have t : ¬ p ∣ B := fun q => g ⟨h,q,L.pos.ne'⟩
    have u : p ≠ 2 := fun e => t (e ▸ L.even)
    let : Fact p.Prime := ⟨h⟩
    exact ⟨h,t,(inertia_iff p u s.property).mpr k⟩
  · rintro ⟨h,t,r⟩
    have u : p ≠ 2 := fun e => t (e ▸ L.even)
    let : Fact p.Prime := ⟨h⟩
    exact ⟨⟨h,(inertia_iff p u s.property).mp r,z.ne_zero⟩,fun g => t g.2.1⟩

def height (B : ℕ) (χ : X ℚ) := ∏ p ∈ support B χ, p

theorem height_rep (B : ℕ) (s : Rep) :
    height B (equiv s) = s.val.natAbs / s.val.natAbs.gcd B := by
  rw [height,support_rep]
  exact Nat.prod_primeFactors_of_squarefree
    ((Int.squarefree_natAbs.mpr s.property).squarefree_of_dvd
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))

#print axioms inertia_iff
#print axioms mem_support
#print axioms height_rep
end FourSelmer.Character
