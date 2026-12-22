import NQBlocks

/-! Use the same square-divisor cutoff for all local conditions and
all denominators. Extra terms have empty inner sums. -/
open Finset
noncomputable section
open scoped Classical
namespace FourSelmer.Sieve

def sift (F : ℕ → Prop) (N : ℕ) := (free N).filter F

lemma sift_mem {F : ℕ → Prop} {N n : ℕ} :
    n ∈ sift F N ↔ n ∈ box N ∧ Squarefree n ∧ F n := by
  simp only [sift,free,mem_filter,and_assoc]

lemma sift_le (F : ℕ → Prop) (N : ℕ) : (sift F N).card ≤ N :=
  (card_le_card (show sift F N ⊆ box N from fun _ h => (sift_mem.mp h).1)).trans_eq (card_box N)

lemma multiples {a : ℕ} (ha : 0 < a) (Y : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ box Y, (if a ∣ n then f n else 0) = ∑ m ∈ box (Y/a), f (a*m) := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun m _ => a*m)
  · intro m h
    obtain ⟨p,u⟩ := box_mem.mp h
    exact mem_filter.mpr ⟨box_mem.mpr ⟨by positivity,by rw [mul_comm];exact Nat.mul_le_of_le_div _ _ _ u⟩,
      dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha h
  · intro n h
    obtain ⟨b,u⟩ := mem_filter.mp h
    obtain ⟨p,y⟩ := box_mem.mp b
    obtain ⟨m,rfl⟩ := u
    exact ⟨m,box_mem.mpr ⟨Nat.pos_of_ne_zero (by intro z;simp [z] at p),
      (Nat.le_div_iff_mul_le ha).2 (by rwa [mul_comm])⟩,rfl⟩
  · intros;rfl

lemma double_sieve (F : ℕ → Prop) {N H : ℕ} (h : N ≤ H) :
    ((sift F N).card:ℝ) = ∑ e ∈ box (Nat.sqrt H),
       mob e * ∑ m ∈ box (N/e^2), if F (e^2*m) then 1 else 0 := by
  let g (e n : ℕ) := if e^2 ∣ n then (if F n then (1:ℝ) else 0) else 0
  calc
    _ = ∑ n ∈ box N, (if Squarefree n then (1:ℝ) else 0) *
         (if F n then 1 else 0) := by
      simp only [sift,free,←sum_boole,sum_filter]
      refine sum_congr rfl fun n _ => ?_
      split <;> simp
    _ = ∑ n ∈ box N, ∑ e ∈ box (Nat.sqrt H), mob e * g e n := by
      refine sum_congr rfl (fun n hn => ?_)
      rw [square_sieve (show n ∈ box H from box_mem.mpr ⟨(box_mem.mp hn).1,(box_mem.mp hn).2.trans h⟩),sum_mul]
      refine sum_congr rfl (fun e _ => ?_)
      by_cases t : e^2 ∣ n <;> simp [t,g]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [←mul_sum]
      exact congrArg (mob e * ·) (multiples (pow_pos (box_mem.mp he).1 2) N
        (fun n => if F n then 1 else 0))

def term (B e : ℕ) : ℝ := if e.Coprime B then mob e else 0
def coefficient (B H : ℕ) : ℝ :=
  ∑ e ∈ box (Nat.sqrt H), term B e / (e:ℝ)^2

lemma term_norm (B e : ℕ) : |term B e| ≤ 1 := by
  rw [term];split
  · exact mob_norm e
  norm_num

variable {B M : ℕ} {F : ℕ → Prop}

lemma expansion (R : Rule B M F) {N H : ℕ} (h : N ≤ H) :
    ((sift F N).card:ℝ) =
      ∑ e ∈ box (Nat.sqrt H), term B e * block F (N/e^2) := by
  rw [double_sieve F h]
  refine sum_congr rfl (fun e _ => ?_)
  rw [block_sum]
  by_cases b : e.Coprime B
  · rw [term,ite_eq_left b]
    congr 1
    exact sum_congr rfl fun m _ => if_congr ((R.square e m).trans (and_iff_right b)) rfl rfl
  · rw [term,ite_eq_right b,zero_mul,sum_eq_zero (fun m _ => ?_),mul_zero]
    exact ite_eq_right (show ¬ F (e^2*m) from fun u => b ((R.square _ _).mp u).1)

#print axioms multiples
#print axioms expansion
end FourSelmer.Sieve
