import Cliques
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Counting random thinning exactly with a powerset. We remove a uniformly chosen
subset R of the set S of unfavorable primes. -/

open Finset
namespace FourSelmer
noncomputable section

theorem centered_powerset (S : Finset ℕ) :
    (∑ R ∈ S.powerset, (2*(R.card : ℝ)-S.card)^2) = 2^S.card * (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_powerset_insert hp,← sum_add_distrib]
    calc
      _ = ∑ R ∈ S.powerset, (2*(2*(R.card : ℝ)-S.card)^2+2) := by
        refine sum_congr rfl fun R hr => ?_
        have hw : p ∉ R := fun h => hp (mem_powerset.mp hr h)
        rw [card_insert_of_notMem hp,card_insert_of_notMem hw]
        push_cast
        ring
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,ih,sum_const,nsmul_eq_mul,card_powerset,
          card_insert_of_notMem hp,pow_succ]
        push_cast
        ring

def light (N : ℕ) (S : Finset ℕ) := S.powerset.filter fun R => 10 * R.card < N

/-- The event |Q - R| > 0.9 N has probability at most 400 / N. -/
theorem light_count {Q S : Finset ℕ} (hs : S ⊆ Q) (hneg : Q.card ≤ 4*S.card) :
    ((light Q.card S).card : ℝ) * (Q.card : ℝ)^2 ≤ 400 * 2^S.card * Q.card := by
  have hpoint (R : Finset ℕ) (hr : R ∈ light Q.card S) :
      (Q.card : ℝ)^2 ≤ 400*(2*(R.card : ℝ)-S.card)^2 := by
    have hr' := (mem_filter.mp hr).2
    have ht : (Q.card : ℝ)+40*R.card ≤ 20*S.card := by
      exact_mod_cast (show Q.card + 40*R.card ≤ 20*S.card by omega)
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) Q.card)
      (show (Q.card : ℝ) ≤ 20*((S.card : ℝ)-2*R.card) by linarith) 2
    nlinarith
  calc
    _ = ∑ _ ∈ light Q.card S, (Q.card : ℝ)^2 := by simp
    _ ≤ ∑ R ∈ light Q.card S, 400*(2*(R.card : ℝ)-S.card)^2 := sum_le_sum hpoint
    _ ≤ ∑ R ∈ S.powerset, 400*(2*(R.card : ℝ)-S.card)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun R _ _ => by positivity
    _ = 400 * 2^S.card * S.card := by rw [← mul_sum,centered_powerset]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

def weightedCount (i : ℕ) (Q S : Finset ℕ) :=
  ∑ l ∈ tuples i Q, (1/2 : ℝ)^((S ∩ l.toFinset).card)

private theorem thinning_filter (i : ℕ) (Q : Finset ℕ) (R : Finset ℕ) :
    tuples i (Q \ R) = (tuples i Q).filter fun l => Disjoint R l.toFinset := by
  ext l
  simp only [mem_filter,mem_tuples,mem_sdiff,disjoint_left,List.mem_toFinset]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,fun a ha => (h₂ a ha).1,h₃⟩,fun _ hr ha => (h₂ _ ha).2 hr⟩
  · rintro ⟨⟨h₁,h₂,h₃⟩,h⟩
    exact ⟨h₁,fun a ha => ⟨h₂ _ ha,fun hr => h hr ha⟩,h₃⟩

private theorem avoid_count (S T : Finset ℕ) :
    (∑ R ∈ S.powerset, if Disjoint R T then (1 : ℝ) else 0) =
    2^S.card * (1/2 : ℝ)^(S ∩ T).card := by
  have he : S.powerset.filter (fun R => Disjoint R T) = (S \ T).powerset := by
    ext R
    simp only [mem_filter,mem_powerset,disjoint_left]
    exact ⟨fun ⟨hs,h⟩ a ha => mem_sdiff.mpr ⟨hs ha,h ha⟩,
      fun h => ⟨fun _ hr => (mem_sdiff.mp (h hr)).1,fun _ hr => (mem_sdiff.mp (h hr)).2⟩⟩
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,card_powerset]
  have he' : (S \ T).card + (S ∩ T).card = S.card := by
    exact card_sdiff_add_card_inter S T
  push_cast
  rw [one_div,inv_pow,← div_eq_mul_inv,eq_div_iff (by positivity),mul_one,← pow_add,he']

/-- The exact expectation identity of the proof, before normalizing by Kᵢ(Q). -/
theorem thinning_identity (i : ℕ) (Q S : Finset ℕ) :
    ∑ R ∈ S.powerset, count i (Q \ R) = 2^S.card * weightedCount i Q S := by
  have hc (R : Finset ℕ) : count i (Q \ R) =
      ∑ l ∈ tuples i Q, if Disjoint R l.toFinset then (1 : ℝ) else 0 := by
    rw [count,thinning_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hc]
  rw [sum_comm]
  simp_rw [avoid_count]
  exact (mul_sum _ _ _).symm

#print axioms centered_powerset
#print axioms light_count
#print axioms thinning_identity
end
end FourSelmer
