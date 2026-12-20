module

public import CasselsArithmetic.BlockProbe
public import CasselsArithmetic.BlockReciprocity

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

variable {I : Type} [Fintype I] {o : Old I} {n D : ℕ} {L : Tail n I}
    {q : Site n I → ℕ}

def outer {J : Type} [Fintype J] (w x y : J → F) : F := dot w x * dot w y

/-- Local expression before calibration. The extra outer product
accounts for the real or dyadic term. -/
def raw {J : Type} [Fintype J] (v : I → ℕ → F) (b : I → F) (f : ℕ → F)
    (t : F) (q : J → ℕ) (x y : J → F) : F :=
  dot (f ∘ q) (x*y) + t * outer (eps ∘ q) x y + ∑ p, b p * outer (v p ∘ q) x y

/-- Only the evaluation on one generator at each auxiliary twist is
needed. This is an arithmetic hypothesis about the local expression. -/
def Tests (o : Old I) (v : I → ℕ → F) (b : I → F) (f : ℕ → F) (t : F) : Prop :=
  ∀ p l, Probe o p l → raw v b f t (fun _ : Unit => p) 1 1 = 0

theorem read_diag {v : I → ℕ → F} {b : I → F} {f : ℕ → F} {t : F}
    (a : Aligned o L q D) (test : Tests o v b f t) (i : Site n I) :
    f (q i) = t * eps (q i) + ∑ p, b p * v p (q i) := by
  obtain ⟨l,_,u⟩ := probe a i 0
  have z := test _ l u
  simp [raw,outer,dot,bit_sq,add_assoc] at z
  exact add_right_cancel (z.trans (twice _).symm)

theorem calibrate {v : I → ℕ → F} {b : I → F} {f : ℕ → F} {t : F}
    (a : Aligned o L q D) (test : Tests o v b f t)
    {x y : Column n I} (silent : term (eps ∘ q) (eps ∘ q) x y = 0) :
    raw v b f t q x y = ∑ p, b p * term (v p ∘ q) (v p ∘ q) x y := by
  have d : dot (f ∘ q) (x*y) = t * dot (eps ∘ q) (x*y) +
      ∑ p, b p * dot (v p ∘ q) (x*y) := by
    simp only [dot,Function.comp_apply,read_diag a test,add_mul,Finset.sum_mul,
      Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i p => b p * (v p (q i) * (x*y) i))]
  have u : dot (eps ∘ q) (x*y) + outer (eps ∘ q) x y = 0 := silent
  simp only [raw,d,term,mul_add,Finset.sum_add_distrib]
  rw [add_right_comm _ _ (t * _),← mul_add,u,mul_zero,zero_add]
  rfl

/-- Cross terms on K × H. No diagonal calibration is needed here. -/
theorem mixed_sum (b : I → F) (x y : Column n I) :
    dot (fun j => ∑ p, b p * barRow o q p j) (x*y) +
      (∑ p, b p * (dot (barRow o q p) x * dot (vRow o q p) y)) =
    ∑ p, b p * term (barRow o q p) (vRow o q p) x y := by
  simp only [term,mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [dot,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]

end Blocks42
end
end CasselsRelations.Arith
