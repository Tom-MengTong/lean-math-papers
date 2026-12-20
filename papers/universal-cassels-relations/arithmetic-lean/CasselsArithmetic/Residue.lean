module

public import CasselsArithmetic.Units
public import CasselsRelations.Stable

@[expose] public section
/-! Split places of a squarefree parameter, without assumptions on
the size or rank of the residue matrix. -/
namespace CasselsRelations.Arith
open Primes Finset Classical
noncomputable section

theorem signed_square {p : ℕ} [hp : Fact p.Prime] {u : ℕ} (hu : p.Coprime u) (a : F) :
    IsSquare ((sign a : ZMod p) * (u : ZMod p)) ↔ eps p * a + nb p u = 0 := by
  have sm : (sign a : ZMod p) ≠ 0 := by rcases binary a with rfl|rfl <;> simp [sign]
  have sg : legendreSym p (sign a : ℤ) = sign (eps p * a) := by
    rcases binary a with rfl|rfl
    · simp [sign]
    rw [mul_one,show sign 1 = -1 by decide]
    by_cases e : eps p = 0
    · rw [e,show sign 0 = 1 by decide, legendreSym.eq_one_iff p (by simp)]
      simpa using (eps_neg hp.out).mp e
    · simp only [sign, e,ite_false]
      apply (legendreSym.eq_neg_one_iff _).mpr
      simpa using mt (eps_neg hp.out).mpr e
  rw [← Int.cast_natCast,← Int.cast_mul,← legendreSym.eq_one_iff p
    (by rw [Int.cast_mul,Int.cast_natCast]; exact mul_ne_zero sm (nz hp.out hu)),
    legendreSym.mul,sg,← sign_nb hu,← sign_add]
  exact ⟨fun h => sign_inj (h.trans (show 1 = sign 0 by decide)),
    fun h => by rw [h]; decide⟩

variable {J : Type} [Fintype J] {D : ℕ} {q g : J → ℕ}

structure SplitData (D : ℕ) (q g : J → ℕ) : Prop where
  sf : Squarefree D
  pr : ∀ i, (q i).Prime
  large : ∀ i, 5 < q i
  dv : ∀ i, q i ∣ D
  inj : Function.Injective q
  root : ∀ i, Root (q i) (g i)

def rest (q : J → ℕ) (i : J) (w : J → F) : ℕ :=
  ∏ j ∈ univ.erase i, if w j = 0 then 1 else q j

def unitPart (D : ℕ) (q g : J → ℕ) (i : J) (w : J → F) : ℕ :=
  rest q i w * (if w i = 0 then 1 else diag D (q i) (g i))

namespace SplitData
variable (s : SplitData D q g) (i : J) (w : J → F)
include s

omit [Fintype J] in
theorem cop_diag : (q i).Coprime (diag D (q i) (g i)) := by
  have sf : Squarefree (q i * (D / q i)) := by rw [Nat.mul_div_cancel' (s.dv i)]; exact s.sf
  exact (Nat.coprime_of_squarefree_mul sf).mul_right (factor_unit (s.pr i) (s.large i) (s.root i))

omit [Fintype J] in
theorem cop_other {j : J} (ne : i ≠ j) : (q i).Coprime (q j) :=
  (Nat.coprime_primes (s.pr i) (s.pr j)).mpr (s.inj.ne ne)

theorem cop_unit : (q i).Coprime (unitPart D q g i w) := by
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.prod_right
    intro j hj
    split
    · exact Nat.coprime_one_right _
    · exact s.cop_other i (mem_erase.mp hj).1.symm
  · split
    · exact Nat.coprime_one_right _
    · exact s.cop_diag i

theorem unit_entry :
    nb (q i) (unitPart D q g i w) = ∑ j, Frame.readMatrix q g D i j * w j := by
  let f (j : J) := if i = j then diag D (q i) (g i) else q j
  have co (j : J) : (q i).Coprime (f j) := by
    unfold f
    split
    · exact s.cop_diag i
    · exact s.cop_other i ‹_›
  have heq : unitPart D q g i w = ∏ j, if w j = 0 then 1 else f j := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    simp only [unitPart,rest,f,ite_true]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1.symm]
  rw [heq,nb_prod (s.pr i) f co]
  apply sum_congr rfl
  intro j _
  rw [mul_comm]
  simp only [Frame.readMatrix,Matrix.of_apply,f]
  split <;> rfl

theorem transpose_entry :
    (∑ j, Frame.readMatrix q g D j i * w j) =
      eps (q i) * (Frame.dot (eps ∘ q) w + w i) + nb (q i) (unitPart D q g i w) := by
  let M := Frame.readMatrix q g D
  have entry (j : J) : M j i = eps (q i) * eps (q j) + M i j +
      (if i = j then eps (q i) else 0) := by
    by_cases eq : i = j
    · subst j
      rcases binary (eps (q i)) with e|e <;> simp [e,add_comm]
      rw [← add_assoc,twice,zero_add]
    · simp only [M,Frame.readMatrix,Matrix.of_apply,eq,Ne.symm eq,ite_false,add_zero]
      exact Primes.reciprocity (s.pr i) (s.pr j) (by have := s.large i;omega)
        (by have := s.large j;omega) (s.inj.ne eq)
  rw [s.unit_entry i w]
  change (∑ j, M j i * w j) = _ + ∑ j, M i j * w j
  simp only [entry,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
    mem_univ,ite_true,mul_assoc,← Finset.mul_sum,Frame.dot,Function.comp_apply]
  ring

end SplitData
end
end CasselsRelations.Arith
