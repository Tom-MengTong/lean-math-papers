import RMBudget
import RMActual

/-! Pass to an arbitrary subset of a long interval. The numerator
uses positivity, never uniformity of the parameter primes. -/
open Finset FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid
namespace FourSelmer.Diag
noncomputable section
variable {S P : Finset ℕ} {E : Panel} {Y d : ℕ} {T : Wants}

lemma periods {f : ℕ → ℝ} (h : ∀ i, f (i % d) = f i) (n : ℕ) :
    ∑ i ∈ range (n*d), f i = n * ∑ i ∈ range d, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [←h (n*d+i),add_comm,Nat.add_mul_mod_self_right,h]

theorem subset_allowance (he : Dense S E) (hP : P ⊆ range Y) (T : Wants) :
    (∑ p ∈ P, allowance E T S p) ≤ (31/32:ℝ)^S.card * (Y + (modulus S:ℝ)) := by
  let d := modulus S
  have hd : 0 < d := prod_pos fun q hq => (he.1 q hq).pos
  have h : Y ≤ (Y/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)|>.le
  have hl : (Y/d+1)*d ≤ Y+d := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right
      (Nat.div_mul_le_self _ _) _
  have hx := sum_le_sum_of_subset_of_nonneg (hP.trans (range_mono h))
    (fun i _ _ => allowance_nn E T S i)
  refine hx.trans ?_
  rw [periods (allowance_period E T S)]
  apply (mul_le_mul_of_nonneg_left (complete_allowance T he) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hl

theorem actual_allowance {n h : ℕ} {m : List ℕ} {Q : Finset ℕ} {l k : ℤ} (ν : Bool)
    (H : Pool8 h Q) (old : Place.Old Q l k) (hm : m ∈ tuples n Q) (big : ∀ q ∈ Q, 34 ≤ q)
    (hP : P ⊆ range Y) (T : Wants) :
    (∑ p ∈ P, allowance (panel ν l k m) T m.toFinset p) ≤
      (31/32:ℝ)^n * (Y + (twist m:ℝ)) := by
  have he : Dense m.toFinset (panel ν l k m) := ⟨fun q hq => (H.in_tuple hm _ hq).1,
    fun q hq _ => panel_rich H old hm hq (big q (Place.from_tuple hm hq))⟩
  have hc : m.toFinset.card = n := (List.toFinset_card_of_nodup
    (pairwise_distinct H.basic hm)).trans ((mem_tuples _ _ _).mp hm).1
  simpa only [hc,modulus,twist] using subset_allowance he hP T

#print axioms actual_allowance
end
end FourSelmer.Diag
