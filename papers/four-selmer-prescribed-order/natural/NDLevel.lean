import NDIntegral
import NQClasses

/-! An explicit choice of a finite product including 2 and all
primes where the elliptic curve has bad reduction. -/
open FourSelmer.Sieve
noncomputable section
namespace FourSelmer.Old
variable (W : WeierstrassCurve ℚ)

def raw : ℕ :=
  2 * (W.a₁.den * (W.a₂.den * (W.a₃.den * (W.a₄.den * (W.a₆.den * (W.Δ⁻¹).den)))))

def level : ℕ := ∏ p ∈ (raw W).primeFactors, p

lemma raw_ne : raw W ≠ 0 := by
  simp only [raw,ne_eq,mul_eq_zero, Rat.den_ne_zero]
  decide

lemma covers {p : ℕ} (q : p.Prime) (g : p ∣ raw W) : p ∣ level W :=
  Finset.dvd_prod_of_mem (fun x => x) (Nat.mem_primeFactors.mpr ⟨q,g,raw_ne W⟩)

theorem allowed : Level (level W) :=
  ⟨Nat.squarefree_prod_primeFactors _,covers W Nat.prime_two (dvd_mul_right _ _)⟩

def Outside (B : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ B → (W.baseChange ℚ_[p]).HasGoodReduction ℤ_[p]

theorem outside [W.IsElliptic] : Outside W (level W) := by
  intro p hp e
  have v : ¬p ∣ raw W := fun g => e (covers W hp.out g)
  simp only [raw,hp.out.dvd_mul,not_or] at v
  obtain ⟨_,a,b,c,d,f,j⟩ := v
  exact reduction W a b c d f j

#print axioms allowed
#print axioms outside
end FourSelmer.Old
