module

public import CasselsRelations.Seed

@[expose] public section

/-! Adjust a seed with primes congruent to 17 modulo 40. This subclass
suffices because both scalar representatives are supported on the sign,
five and the split primes. The sign evaluates to zero and five to one. -/
namespace CasselsRelations.Primes
open Finset

def Fresh (N b l : ℕ) : Prop := l.Prime ∧ N < l ∧ b < l ∧ l ≡ 17 [MOD 40]

structure Batch (N b : ℕ) (S : Finset ℕ) : Prop where
  fresh : ∀ l ∈ S, Fresh N b l
  fixed : (∏ l ∈ S, l) ≡ 1 [MOD N]

section
variable {N b l : ℕ} {S : Finset ℕ}

theorem Fresh.cop (f : Fresh N b l) (hN : 0 < N) : l.Coprime N :=
  f.1.coprime_iff_not_dvd.mpr fun h => f.2.1.not_ge (Nat.le_of_dvd hN h)

theorem Fresh.epsilon (f : Fresh N b l) : eps l = 0 := by
  have e : l%4 = 1 := f.2.2.2.of_dvd (show 4 ∣ 40 by decide)
  simp [eps,e]

theorem Fresh.inert (f : Fresh N b l) (hN : 5 < N) : nb l 5 = 1 :=
  inert5 l f.1 (hN.trans f.2.1) (.inl ((f.2.2.2.of_dvd (by decide : 5 ∣ 40)).trans (by decide)))

theorem Batch.squarefree (s : Batch N b S) : Squarefree (∏ l ∈ S, l) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun i hi j hj ne => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (s.fresh i hi).1 (s.fresh j hj).1).mpr ne))
    fun i hi => (s.fresh i hi).1.prime.squarefree

theorem Batch.pos (s : Batch N b S) : 0 < ∏ l ∈ S, l :=
  Finset.prod_pos fun i hi => (s.fresh i hi).1.pos

theorem Batch.cop (s : Batch N b S) (hN : 0 < N) : N.Coprime (∏ l ∈ S, l) :=
  Nat.Coprime.prod_right fun i hi => ((s.fresh i hi).cop hN).symm

theorem Batch.beyond (s : Batch N b S) (h : S.Nonempty) : b < ∏ l ∈ S, l := by
  obtain ⟨l,hl⟩ := h
  exact (s.fresh l hl).2.2.1.trans_le (Nat.le_of_dvd s.pos (Finset.dvd_prod_of_mem id hl))

theorem Batch.append {T : Finset ℕ} (s : Batch N b S)
    (t : Batch N (max b (S.sup id)) T) : Disjoint S T ∧ Batch N b (S ∪ T) := by
  have dis : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun l hs ht => ?_
    have le : l ≤ S.sup id := Finset.le_sup (f := id) hs
    exact (t.fresh l ht).2.2.1.not_ge (le.trans (le_max_right _ _))
  refine ⟨dis,⟨?_,?_⟩⟩
  · intro l hl
    rcases mem_union.mp hl with h|h
    · exact s.fresh l h
    obtain ⟨pr,gt,big,eq⟩ := t.fresh l h
    exact ⟨pr,gt,(le_max_left _ _).trans_lt big,eq⟩
  · rw [prod_union dis]
    simpa using s.fixed.mul t.fixed

end
variable {b : ℕ} {S : Finset ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {t : Request I J}
namespace Seed
variable (s : Seed o t)

def N : ℕ := o.M * s.D
def extend (S : Finset ℕ) := s.D * ∏ l ∈ S, l

theorem base_dvd : o.M ∣ s.N := dvd_mul_right _ _
theorem D_dvd : s.D ∣ s.N := dvd_mul_left _ _
theorem q_dvd (j : J) : s.q j ∣ s.N := dvd_trans (s.dvd j) s.D_dvd
theorem forty : 40 ∣ s.N := dvd_trans o.dvd s.base_dvd
theorem positive : 0 < s.N := Nat.mul_pos o.pos s.admissible.1
theorem high : 5 < s.N := o.gt.trans_le (Nat.le_of_dvd s.positive s.base_dvd)

theorem extend_admissible (h : Batch s.N b S) : Admissible o (s.extend S) := by
  unfold extend
  refine ⟨Nat.mul_pos s.admissible.1 h.pos, (Nat.squarefree_mul
    ((h.cop s.positive).of_dvd_left s.D_dvd)).mpr ⟨s.admissible.2.1,h.squarefree⟩,?_⟩
  exact ((h.fixed.of_dvd s.base_dvd).mul_left s.D).trans (by rw [mul_one]; exact s.cls)

theorem extend_diagonal (h : Batch s.N b S) (i : J) (g : ℕ) (hg : Root (s.q i) g) :
    nb (s.q i) (diag (s.extend S) (s.q i) g) = t.R i i := by
  unfold extend
  rw [diag_mul (s.dvd i), nb_congr ((h.fixed.of_dvd (s.q_dvd i)).mul_left _),mul_one]
  exact s.diagonal i g hg

theorem extend_large (h : Batch s.N b S) (hne : S.Nonempty) : b < s.extend S :=
  (h.beyond hne).trans_le (Nat.le_of_dvd (s.extend_admissible h).1 (dvd_mul_left _ _))

theorem fresh_prime (b : ℕ) (c : J → F) :
    ∃ l, Fresh s.N b l ∧ ∀ j, nb l (s.q j) = c j := by
  have sys : System 40 Finset.univ s.q :=
    ⟨s.pos.sys.prime,s.pos.sys.odd,
      fun i hi => (s.pos.sys.cop i hi).of_dvd_right o.dvd,s.pos.sys.inj⟩
  obtain ⟨l,large,pr,e,h⟩ := prime_bits sys (by decide)
    (by decide : Nat.Coprime 17 40) c (max s.N b)
  have f : Fresh s.N b l := ⟨pr,(le_max_left _ _).trans_lt large,
    (le_max_right _ _).trans_lt large,e⟩
  refine ⟨l,f,fun i => ?_⟩
  have ne := (Nat.coprime_primes (s.prime i) pr).mp
    (((f.cop s.positive).of_dvd_right (s.q_dvd i)).symm)
  rw [reciprocity (s.prime i) pr (by have := s.gt i; omega)
    (by have := s.high.trans f.2.1; omega) ne, f.epsilon,mul_zero,zero_add,h i (mem_univ _)]

end Seed
end CasselsRelations.Primes
