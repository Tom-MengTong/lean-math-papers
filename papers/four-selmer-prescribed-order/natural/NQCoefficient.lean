import NQCount

/-! No infinite Euler product is needed. A common positive finite
coefficient cancels in the normalized local weights. -/
open Finset
noncomputable section
open scoped Classical
namespace FourSelmer.Sieve

lemma telescope {n : ℕ} (h : 0 < n) :
    1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast h
  field_simp
  linarith

lemma after_squares {L N : ℕ} (h : 0 < L) (v : L ≤ N) :
    ∑ e ∈ Icc (L+1) N, 1/(e:ℝ)^2 ≤ 1/L-1/(N:ℝ) := by
  induction N, v using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith only [ih,telescope (h.trans_le hn)]

lemma tail_squares {L : ℕ} (h : 0 < L) (N : ℕ) :
    ∑ e ∈ Icc (L+1) N, 1/(e:ℝ)^2 ≤ 1/(L:ℝ) := by
  by_cases v : L ≤ N
  · exact (after_squares h v).trans (sub_le_self _ (by positivity))
  rw [Icc_eq_empty_of_lt (by omega : N<L+1),sum_empty];positivity

lemma squares (N : ℕ) : ∑ e ∈ box N, 1/(e:ℝ)^2 ≤ 2 := by
  by_cases h : 0 < N
  · rw [box,show Icc 1 N = insert (1:ℕ) (Icc (1+1) N) by ext;simp;omega,
      sum_insert (by simp)]
    have u := tail_squares (by decide : 0<1) N
    norm_num at u ⊢
    linarith
  simp [show N=0 by omega,box]

lemma term_one (B : ℕ) : term B 1 = 1 := by
  rw [term, ite_eq_left (Nat.coprime_one_left _)]
  simpa using mob_sum 1

lemma free_coefficient (B : ℕ) {N : ℕ} (h : 2 ≤ N) :
    1/4+1/(N:ℝ) ≤ ∑ e ∈ box N, term B e / (e:ℝ)^2 := by
  induction N,h using Nat.le_induction with
  | base =>
    rw [box, sum_Icc_succ_top (a:=1) (b:=1) (by decide)]
    norm_num [term_one]
    linarith only [(abs_le.mp (term_norm B 2)).1]
  | succ n hn ih =>
    rw [box,sum_Icc_succ_top (by omega),Nat.cast_succ]
    have u := (abs_le.mp (term_norm B (n+1))).1
    have t := div_le_div_of_nonneg_right u (sq_nonneg ((n:ℝ)+1))
    unfold box at ih
    rw [neg_div] at t
    linarith only [ih,t,telescope (by omega : 0<n)]

theorem coefficient_pos (B : ℕ) {H : ℕ} (h : 0 < H) :
    1/4 ≤ coefficient B H := by
  have a := Nat.sqrt_pos.mpr h
  unfold coefficient
  rcases (show H.sqrt=1 ∨ 2 ≤ H.sqrt by omega) with u|u
  · rw [u,box]
    norm_num [term_one]
  exact (le_add_of_nonneg_right (by positivity)).trans (free_coefficient B u)

#print axioms coefficient_pos
#print axioms tail_squares
end FourSelmer.Sieve
