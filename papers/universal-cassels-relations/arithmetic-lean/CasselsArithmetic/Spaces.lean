module

public import CasselsArithmetic.SplitPlaces

@[expose] public section
/-! Quantifying over the local roots eliminates all choices.
Aligning the matrix then identifies the two spaces of exponents. -/
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Finset Classical
noncomputable section
variable {J : Type} [Fintype J] {D : ℕ} {q g : J → ℕ}

def passes (D : ℕ) (q : J → ℕ) (w : J → F) (A C : F) : Prop :=
  ∀ (i : J) [Fact (q i).Prime] (r : ℤ_[q i]), r^2 = 5 → localTest D q i w A C r

theorem row_zeros [DecidableEq J] (M : Matrix J J F) (w : J → F) :
    (∀ i, (∑ j, M i j * w j) = 0) ↔ ∀ y, Matrix.toBilin' M y w = 0 := by
  constructor
  · intro h y
    rw [Matrix.toBilin'_apply]
    simp only [mul_assoc,← mul_sum,h,mul_zero,sum_const_zero]
  · intro h i
    simpa [Matrix.toBilin'_apply,Pi.single_apply,ite_mul] using h (Pi.single i 1)

theorem col_zeros [DecidableEq J] (M : Matrix J J F) (w : J → F) :
    (∀ i, (∑ j, M j i * w j) = 0) ↔ ∀ y, Matrix.toBilin' M w y = 0 := by
  rw [show (∀ i, (∑ j, M j i * w j) = 0) ↔ (∀ i, (∑ j, M.transpose i j * w j) = 0) from Iff.rfl,
      row_zeros]
  apply forall_congr'
  intro y
  rw [Matrix.toBilin'_apply,Matrix.toBilin'_apply,Finset.sum_comm]
  apply iff_of_eq
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Matrix.transpose_apply]
  ring

namespace SplitData
variable (s : SplitData D q g) (w : J → F)
include s

omit [Fintype J] in
theorem alternate (i : J) [Fact (q i).Prime] {r : ℤ_[q i]} (hr : r^2 = 5) :
    ∃ g' : J → ℕ, SplitData D q g' ∧ PadicInt.toZMod r = g' i ∧
      readMatrix q g' D = readMatrix q g D := by
  let g' := Function.update g i (PadicInt.toZMod r).val
  have root (j) : Root (q j) (g' j) := by
    by_cases e : j = i
    · subst j
      simpa only [g',Root,Function.update_self,ZMod.natCast_zmod_val,map_pow,map_ofNat] using congrArg PadicInt.toZMod hr
    · simpa [g',e] using s.root j
  refine ⟨g',{s with root := root},by simp only [g',Function.update_self,ZMod.natCast_zmod_val],?_⟩
  ext j k
  simp only [readMatrix,Matrix.of_apply]
  split
  · have c := (Nat.coprime_mul_iff_right.mp (s.cop_diag j)).1
    rw [Primes.diag,Primes.diag,nb_mul (s.pr j) c (factor_unit (s.pr j) (s.large j) (root j)),
      nb_mul (s.pr j) c (factor_unit (s.pr j) (s.large j) (s.root j)),
      factor_bit (s.pr j) (s.large j) (root j) (s.root j)]
  · rfl

theorem target_passes [DecidableEq J] :
    passes D q w 0 0 ↔ ∀ y, Matrix.toBilin' (readMatrix q g D) y w = 0 := by
  rw [← row_zeros]
  constructor
  · intro h i
    let _ : Fact (q i).Prime := ⟨s.pr i⟩
    obtain ⟨r,e,u⟩ := s.lift_root i
    exact (s.target_local i w r u).mp (h i r e)
  · intro h i _ r e
    obtain ⟨g',s',u,m⟩ := s.alternate i e
    rw [s'.target_local i w r u,m]
    exact h i

theorem source_passes [DecidableEq J] :
    passes D q w (dot (eps ∘ q) w) 1 ↔ ∀ y, Matrix.toBilin' (readMatrix q g D) w y = 0 := by
  rw [← col_zeros]
  constructor
  · intro h i
    let _ : Fact (q i).Prime := ⟨s.pr i⟩
    obtain ⟨r,e,u⟩ := s.lift_root i
    exact (s.source_local i w r u).mp (h i r e)
  · intro h i _ r e
    obtain ⟨g',s',u,m⟩ := s.alternate i e
    rw [s'.source_local i w r u,m]
    exact h i

end SplitData

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {f : Site n I → ℕ}

theorem from_aligned (s : Aligned o L f D) :
    ∃ g : Site n I → ℕ, SplitData D f g := by
  choose g hg using s.roots
  have pr (i) := s.system.prime i (mem_univ _)
  refine ⟨g,s.admissible.2.1,pr,?_,fun i => ((s.split _ (pr i)).mpr ⟨i,rfl⟩).1,
    fun _ _ h => s.system.inj (mem_univ _) (mem_univ _) h,hg⟩
  intro i
  have ho := s.system.odd i (mem_univ _)
  have h5 : f i ≠ 5 := fun e => (pr i).coprime_iff_not_dvd.mp
    (s.system.cop i (mem_univ _)) (e.symm ▸ o.five)
  have h4 : f i ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr i)
  have h3 : f i ≠ 3 := by
    intro e
    have he := hg i
    rw [e] at he
    exact (by decide : ∀ z : ZMod 3, z^2 ≠ 5) _ he
  omega

theorem split_spaces (s : Aligned o L f D) (w : Column n I) :
    (passes D f w 0 0 ↔ ∃ v : Vec n, w = embed L (v,0)) ∧
    (passes D f w (dot (eps ∘ f) w) 1 ↔ ∃ k : Vec n, w = embed L (0,k)) := by
  obtain ⟨u,h⟩ := from_aligned s
  rw [h.target_passes,h.source_passes,s.matrix u h.root,matrix_left,matrix_right]
  exact ⟨Iff.rfl,Iff.rfl⟩

end
end CasselsRelations.Arith
