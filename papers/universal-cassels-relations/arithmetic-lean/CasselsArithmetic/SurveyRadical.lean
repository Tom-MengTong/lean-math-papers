module

public import CasselsArithmetic.FixedTwistBlocks

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Survey
open Primes CasselsRelations.Frame FixedTwist
variable {J : Type} [Fintype J] [DecidableEq J] {D : ℕ} {q l : J → ℕ}
    (s : SplitData D q l)
def diagonal (D : ℕ) (q l : J → ℕ) (j : J) := nb (q j) (diag D (q j) (l j))

theorem transpose (x y : J → F) :
    evaluation q (diagonal D q l) x y = Matrix.toBilin' (readMatrix q l D) y x := by
  rw [evaluation,Matrix.toBilin'_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = i
  · subst i
    simp [readMatrix,diagonal]
    ring
  simp [readMatrix,e,Ne.symm e]
  ring

include s in
theorem silent (x y : J → F)
    (e : (passes D q x (dot (eps ∘ q) x) 1 ∧ passes D q y (dot (eps ∘ q) y) 1) ∨
      (passes D q x 0 0 ∧ passes D q y 0 0)) :
    pair (eps ∘ q) (eps ∘ q) x y = 0 := by
  rw [← FixedTwist.symmetric s.pr (fun i => by have := s.large i; omega) s.inj
    (diagonal D q l),transpose,transpose]
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · rw [(s.source_passes y).mp j,(s.source_passes x).mp i,zero_add]
  rw [(s.target_passes x).mp i,(s.target_passes y).mp j,zero_add]

end Survey
end
end CasselsRelations.Arith
