import TTSection

/-! The entire marked subspace is already normalized at the two
distinguished primes. This is valid without the span hypothesis. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid FourSelmer.Chart FourSelmer.Flip
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {ν : Bool} {l k : ℤ} {p d r : ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    [(model ν l k p d).IsElliptic]

lemma modulus_dvd {I : Finset ℕ} (h : I ⊆ d.primeFactors) : modulus I ∣ d :=
  (prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd _)

lemma test_outside {q : ℕ} [Fact q.Prime] (h : ¬ q ∣ d)
    {x : Two (model ν l k p d) τ σ} (hx : x ∈ markedSet τ σ ν l k p d) :
    vbit q x = 0 := by
  obtain ⟨L,a,e⟩ := hx
  have g : ¬q ∣ modulus L.1 * modulus L.2 := by
    intro hg
    rcases (Fact.out : q.Prime).dvd_mul.mp hg with b|b
    · exact h (b.trans (modulus_dvd a.1.1))
    · exact h (b.trans (modulus_dvd a.2.1.1))
  have t : Represents x (2*d*leftShift ν l p) (2*d*rightShift ν l k p)
      (↑(modulus L.1 * modulus L.2)) (modulus L.2) (modulus L.1) := by
    rw [Nat.cast_mul]
    exact e
  rw [t.vbit_eq,Family.val_sign q (.inl rfl),multiplicity_eq_zero_of_not_dvd g]
  simp

variable (s : RowSize l k p d) (t : Pivotal ν l k p d r)
include s t

theorem Pivotal.normal {x : Two (model ν l k p d) τ σ}
    (hx : x ∈ markedSet τ σ ν l k p d) : t.test s x = 0 := by
  let _ : Fact p.Prime := ⟨s.prime⟩
  let _ : Fact r.Prime := ⟨t.prime⟩
  have h := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero s.nonzero) s.small
  exact Prod.ext (test_outside h hx) (test_outside t.out hx)

theorem Pivotal.rigid {x y : Two (model ν l k p d) τ σ}
    (hx : x ∈ markedSet τ σ ν l k p d) (hy : y ∈ markedSet τ σ ν l k p d)
    (h : x-y ∈ torsionPart _ τ σ) : x = y :=
  t.test_inj s h ((t.normal s hx).trans (t.normal s hy).symm)

#print axioms Pivotal.normal
#print axioms Pivotal.rigid
end FourSelmer.Pick
