import NQSquare

/-! Periodic unit conditions and their counting functions, with a
uniform bound even if the final block is empty. -/
open Finset FourSelmer.Walk
noncomputable section
open scoped Classical
namespace FourSelmer.Sieve

structure Rule (B M : ℕ) (F : ℕ → Prop) : Prop where
  pos : 0 < M
  period : ∀ m n, m ≡ n [MOD M] → (F m ↔ F n)
  square : ∀ e n, F (e^2*n) ↔ e.Coprime B ∧ F n

def block (F : ℕ → Prop) (N : ℕ) : ℝ := Walk.count (box N) id {n | F n}
def density (M : ℕ) (F : ℕ → Prop) := block F M / M

lemma block_sum (F : ℕ → Prop) (N : ℕ) :
    block F N = ∑ n ∈ box N, if F n then (1:ℝ) else 0 := by
  simp only [block,Walk.count,id_eq,Set.mem_ofPred_eq]

lemma box_range {A : Type} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    ∑ n ∈ box N, f n = ∑ i ∈ range N, f (1+i) := by
  rw [show box N = Ico 1 (N+1) by ext;simp [box],sum_Ico_eq_sum_range]
  simp

lemma block_mono (F : ℕ → Prop) : Monotone (block F) := by
  intro m n h
  rw [block_sum,block_sum]
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) ?_
  intro i _ _
  split <;> norm_num

lemma density_bounds (M : ℕ) (F : ℕ → Prop) :
    0 ≤ density M F ∧ density M F ≤ 1 := by
  have a : 0 ≤ block F M := count_nn _ _ _
  have b : block F M ≤ M := (count_le (box M) id {n | F n}).trans_eq (by rw [card_box])
  exact ⟨div_nonneg a (by positivity),div_le_one_of_le₀ b (by positivity)⟩

variable {B M N : ℕ} {F : ℕ → Prop}

lemma exact_blocks (R : Rule B M F) (k : ℕ) :
    block F (k*M) = k*block F M := by
  induction k with
  | zero => simp [block_sum,box]
  | succ k ih =>
    rw [block_sum,box_range] at ih
    rw [Nat.succ_mul,block_sum,box_range,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    rw [block_sum,box_range]
    refine sum_congr rfl (fun i _ => ?_)
    have y := R.period (1+(k*M+i)) (1+i) (by
      rw [show 1+(k*M+i) = 1+i+k*M by omega]
      exact Nat.add_mul_mod_self_right _ _ _)
    simp only [y]

lemma block_error (R : Rule B M F) (N : ℕ) :
    |block F N - N*density M F| ≤ M := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast R.pos
  let k := N / M
  have a : k*M ≤ N := Nat.div_mul_le_self N M
  have b : N < (k+1)*M := by rw [mul_comm];exact Nat.lt_mul_div_succ N R.pos
  have x := block_mono F a
  have y := block_mono F b.le
  rw [exact_blocks R] at x
  rw [exact_blocks R,Nat.cast_succ] at y
  have s : (M:ℝ)*density M F = block F M := mul_div_cancel₀ _ hp.ne'
  obtain ⟨u,v⟩ := density_bounds M F
  have a' : (k:ℝ)*M ≤ N := by exact_mod_cast a
  have b' : (N:ℝ) ≤ (k+1)*M := by exact_mod_cast b.le
  rw [←s] at x y
  exact abs_le.mpr (by constructor <;> linarith only [x,y,
    mul_le_mul_of_nonneg_right a' u,mul_le_mul_of_nonneg_right b' u,
    mul_le_of_le_one_right hp.le v])

lemma round_div (N : ℕ) {b : ℕ} (hb : 0 < b) :
    0 ≤ (N:ℝ)/b - (N/b:ℕ) ∧ (N:ℝ)/b - (N/b:ℕ) ≤ 1 := by
  have p : 0 < (b:ℝ) := by exact_mod_cast hb
  constructor
  · rw [sub_nonneg, le_div_iff₀ p]
    exact_mod_cast Nat.div_mul_le_self N b
  rw [sub_le_iff_le_add,div_le_iff₀ p,add_comm,mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ N hb).le

lemma block_div (R : Rule B M F) (N : ℕ) {b : ℕ} (hb : 0 < b) :
    |block F (N/b) - (N:ℝ)/b*density M F| ≤ M+1 := by
  have t := abs_le.mp (block_error R (N/b))
  have a := round_div N hb
  have d := density_bounds M F
  have low := mul_nonneg a.1 d.1
  have high := (mul_le_of_le_one_right a.1 d.2).trans a.2
  exact abs_le.mpr (by constructor <;> linarith only [t.1,t.2,low,high])

#print axioms exact_blocks
#print axioms block_div
end FourSelmer.Sieve
