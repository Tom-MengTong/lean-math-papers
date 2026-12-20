module

public import CasselsArithmetic.FixedTwistAlternation

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FixedTwist
open Primes CasselsRelations.Frame Blocks42
variable {I J : Type} [Fintype I] [Fintype J] {q : J → ℕ} {o : Old I}

def barVec (o : Old I) (q : J → ℕ) (i : I) := bar o i ∘ q
def vec (o : Old I) (q : J → ℕ) (i : I) := v o i ∘ q

omit [Fintype J] in
theorem reverse (a : ∀ j, Nat.Prime (q j)) (b : ∀ j, 2 < q j)
    (cop : ∀ i j, o.p i ≠ q j) (w : I → F) (c : F) :
    read (barVec o q) w (eps ∘ q) c =
    read (vec o q) w (eps ∘ q) (c + dot w (eps ∘ o.p)) := by
  funext j
  simp only [read,barVec,vec,bar,v,Function.comp_apply,
    Primes.reciprocity (Trace.pr o _) (a j) (o.sys.odd _ (Finset.mem_univ _)) (b j) (cop _ j),
    dot,mul_add,add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc,add_assoc]

def evaluation (q : J → ℕ) (d : J → F) (x y : J → F) :=
  ∑ i, ∑ j, x i * (if i=j then d i else nb (q j) (q i)) * y j

theorem symmetric (a : ∀ j, Nat.Prime (q j)) (b : ∀ j, 2 < q j)
    (inj : Function.Injective q) (d x y : J → F) :
    evaluation q d x y + evaluation q d y x = pair (eps ∘ q) (eps ∘ q) x y := by
  have diag : dot (eps ∘ q) (x*y) =
      ∑ i, ∑ j, if i=j then eps (q i) * (x i * y i) else 0 := by simp [dot]
  unfold evaluation
  rw [Finset.sum_comm (f := fun i j =>
        y i * (if i=j then d i else nb (q j) (q i)) * x j),pair,diag,dot,dot,Finset.sum_mul]
  simp only [Function.comp_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,
      show y i * d i * x i = x i * d i * y i by ring,twice,
      show eps (q i) * x i * (eps (q i) * y i) = eps (q i) * (x i*y i) by
        rw [mul_mul_mul_comm,bit_sq],twice]
  simp only [ite_eq_right e,ite_eq_right (Ne.symm e),zero_add]
  rw [Primes.reciprocity (a i) (a j) (b i) (b j) (inj.ne e)]
  calc
    _ = eps (q i) * x i * (eps (q j) * y j) +
        (x i * nb (q i) (q j) * y j + x i * nb (q i) (q j) * y j) := by ring
    _ = _ := by rw [twice,add_zero]

end FixedTwist
end
end CasselsRelations.Arith
