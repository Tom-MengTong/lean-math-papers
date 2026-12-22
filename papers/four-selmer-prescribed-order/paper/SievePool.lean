import Sieve

/-! Two applications of the quadratic large sieve to the twisting pool in §6. -/

open Finset
namespace FourSelmer

/-- Odd positive squarefree indices in the sieve. -/
def star (B : ℕ) := (Icc 1 B).filter (fun m => Odd m ∧ Squarefree m)

/-- A subset of the twisting primes. The lower bound Z/2 is unnecessary here. -/
def Pool (Z : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ q ∈ Q, q.Prime ∧ q % 4 = 1 ∧ q ≤ Z

noncomputable def score (Q : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ q ∈ Q, (jacobiSym (q : ℤ) m : ℝ)

def neighbors (Q : Finset ℕ) (m : ℕ) :=
  Q.filter fun q : ℕ => jacobiSym (q : ℤ) m = 1

variable {Z U : ℕ} {Q A : Finset ℕ}

theorem Pool.subset_star (hq : Pool Z Q) : Q ⊆ star Z := by
  intro q h
  obtain ⟨hp,hr,hb⟩ := hq q h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hb⟩, Nat.odd_iff.mpr (by omega),hp.squarefree⟩

theorem Pool.score_eq (hq : Pool Z Q) (m : ℕ) (hm : m ∈ Q) :
    score Q m = 2 * ((neighbors Q m).card : ℝ) - (Q.card - 1 : ℝ) := by
  have hp := (hq m hm).1
  have hsym (n : ℕ) (hn : n ∈ Q) :
      (jacobiSym (n : ℤ) m : ℝ) =
        2 * (if jacobiSym (n : ℤ) m = 1 then (1 : ℝ) else 0) -
          (1 - if n = m then 1 else 0) := by
    by_cases e : n = m
    · subst n
      have hz : jacobiSym (m : ℤ) m = 0 := by
        apply jacobiSym.eq_zero_iff.mpr
        exact ⟨hp.ne_zero, by simpa [Int.gcd_eq_natAbs] using hp.ne_one⟩
      simp [hz]
    have hc := (Nat.coprime_primes (hq n hn).1 hp).mpr e
    have hg : Int.gcd n m = 1 := by simpa [Int.gcd_eq_natAbs] using hc.gcd_eq_one
    rcases jacobiSym.eq_one_or_neg_one hg with h|h <;> norm_num [h,e]
  unfold score neighbors
  rw [sum_congr rfl hsym, sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← sum_filter]
  simp [hm]

/-- A single constant controls both uses, uniformly in the index subset. -/
theorem score_sieve (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U Z : ℕ}, 0 < U → 0 < Z →
      ∀ {A Q : Finset ℕ}, A ⊆ star U → Q ⊆ star Z →
      ∑ m ∈ A, (score Q m)^2 ≤ C * ((U : ℝ)*Z)^ε * (U + (Z : ℝ)) * Q.card := by
  obtain ⟨C,hC,H⟩ := QuadraticLargeSieve.quadratic_large_sieve ε hε
  refine ⟨C,hC,?_⟩
  intro U Z hu hz A Q ha hq
  let f := fun n : ℕ => if n ∈ Q then (1 : ℂ) else 0
  have hsum (m : ℕ) : (score Q m : ℂ) =
      ∑ n ∈ star Z, f n * (jacobiSym (n : ℤ) m : ℂ) := by
    rw [← sum_subset hq (f := fun n => f n * (jacobiSym (n : ℤ) m : ℂ))
      (fun n _ hn => by simp [f,hn])]
    unfold score
    push_cast
    exact sum_congr rfl fun n hn => by simp [f,hn]
  have hl (m : ℕ) : (score Q m)^2 =
      ‖∑ n ∈ star Z, f n * (jacobiSym (n : ℤ) m : ℂ)‖^2 := by
    rw [← hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm : (∑ n ∈ star Z, ‖f n‖ ^ 2) = (Q.card : ℝ) := by
    rw [← sum_subset hq (f := fun n => ‖f n‖^2) (fun n _ hn => by simp [f,hn])]
    exact (sum_congr rfl (fun n hn => show ‖f n‖^2 = (1 : ℝ) by simp [f,hn])).trans
      (by simp)
  refine (sum_le_sum_of_subset_of_nonneg ha (fun m _ _ => sq_nonneg (score Q m))).trans ?_
  simp_rw [hl]
  rw [← hnorm]
  exact H U Z hu hz f

#print axioms Pool.score_eq
#print axioms score_sieve
end FourSelmer
