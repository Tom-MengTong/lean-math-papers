module

public import CasselsArithmetic.GlobalTagPrimary

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace GlobalTag
open Primes CasselsRelations.Frame
open ResiduePair hiding scalar
variable {J : Type} [Fintype J] {D : ℕ} {q g : J → ℕ}
    (t : SplitData D q g) (x : J → F)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "sgnRep" => scalar q (dot (eps ∘ q) x) 0 x
local notation "pos" => scalar q 0 0 x
set_option maxHeartbeats 800000


theorem product {σ : G} {v : J → F} (m : ∀ i, Mixed.Reads σ (q i) (v i)) :
    Mixed.Reads σ (pos:Closure) (dot v x) := by
  simp only [scalar,mag,ite_true,one_mul,Primes.sign,dot]
  rw [Int.cast_natCast,Nat.cast_prod]
  apply Mixed.Reads.prod
  intro i _
  rcases binary (x i) with e|e
  · simp only [e,ite_true,Nat.cast_one,mul_zero]
    exact ⟨1,by simp,by simp⟩
  simpa [e] using m i

theorem signed_product {σ : G} {v : J → F} (m : ∀ i, Mixed.Reads σ (q i) (v i))
    {a b : F} (e : Mixed.Reads σ (-1) b) :
    Mixed.Reads σ (scalar q a 0 x:Closure) (b * a + dot v x) := by
  have p := product x m
  rcases binary a with rfl|rfl
  · simpa using p
  simpa [scalar,Primes.sign] using e.mul p

include t in
theorem nonzero (a : F) : (scalar q a 0 x:Closure) ≠ 0 := by
  have v : scalar q a 0 x ≠ 0 := mul_ne_zero (by unfold Primes.sign; split <;> norm_num)
    (Int.ofNat_ne_zero.mpr (t.magnitude x).ne')
  exact_mod_cast v

variable {p : ℕ} [hp : Fact p.Prime]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    {s f : AbsoluteGaloisGroup ℚ_[p]} (r : Generator (p := p) f)
    (odd : 2 < p) (d : ∀ i, p ≠ q i)
local notation "σ" => absoluteGaloisGroupMap τ f

include t r odd d in
theorem old_pos : Mixed.Reads σ (pos:Closure) (dot (nb p ∘ q) x) :=
  product x (fun i => prime_read τ r odd ((Nat.coprime_primes hp.out (t.pr i)).mpr (d i)))

include t r odd d in
theorem old_signed :
    Mixed.Reads σ (sgnRep:Closure) (dot (fun i => nb (q i) p) x) := by
  have m : dot (fun i => nb (q i) p) x = eps p * dot (eps ∘ q) x + dot (nb p ∘ q) x := by
    simp only [dot,Function.comp_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := Primes.reciprocity hp.out (t.pr i) odd (by have := t.large i;omega) (d i)
    rw [h]
    ring
  rw [m]
  exact signed_product x (fun i => prime_read τ r odd ((Nat.coprime_primes hp.out
    (t.pr i)).mpr (d i))) (UpperEntry.neg_read τ odd r)

end GlobalTag
end
end CasselsRelations.Arith
