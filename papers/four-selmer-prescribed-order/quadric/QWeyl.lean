import QRound
import QDiff
/-! A uniform estimate for every initial segment of a sharp box. The
coefficient loss is kept as 1+|b|P until after summation in frequency. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section
variable {P n : ℕ} {b θ r T : ℝ}

def L (P : ℕ) := 1 + log (5*(P:ℝ))

lemma L_one (hp : 0 < P) : 1 ≤ L P := by
  have h : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  exact le_add_of_nonneg_right (log_nonneg (by linarith))

lemma har_L (hn : n ≤ 5*P) (_hp : 0 < P) : har n ≤ L P := by
  refine (har_inc hn).trans ?_
  simpa only [L,Nat.cast_mul,Nat.cast_ofNat] using har_le (5*P)

lemma weyl_raw (hb : b ≠ 0) :
    ‖pulse b θ r n‖^2 ≤
      2*((4*|b| *n+3) * (2*n + (1/|b|)*har n)) := by
  have h := round_sum (α:=2*b) (N:=n) (w:=fun h => ‖corr b θ r n h‖)
    (U:=n) (mul_ne_zero (by norm_num) hb) (Nat.cast_nonneg _)
    (fun h _ => ⟨norm_nonneg _,corr_trivial _ _ _ _ _,corr_space _ _ _ _ _⟩)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    show 2*(1/(2*|b|)) = 1/|b| by ring,
    show 2*(2*|b|) = 4*|b| by ring] at h
  exact (upper_bound n (atom b θ r) (atom_norm b θ r)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))

lemma weyl_big (hp : 0 < P) (hn : n ≤ 5*P) (ht : 2 < T) (hs : T ≤ 1+|b| *P^2) :
    ‖pulse b θ r n‖^2*T ≤ (32*P*L P*(1+|b| *P))^2 := by
  have hn' : (n:ℝ) ≤ 5*P := by exact_mod_cast hn
  have hb : b ≠ 0 := by intro h; simp [h] at hs; linarith
  have hx := L_one hp
  have hx' : 0 ≤ L P := by linarith
  have hy := har_pos n
  have ha : 4*|b| *n+3 ≤ 20*(1+|b| *P) := by
    linarith [mul_le_mul_of_nonneg_left hn' (abs_nonneg b)]
  have hc : (2*n + 1/|b| *har n)*|b| ≤ 10*L P*(1+|b| *P) := by
    have hb' := abs_pos.mpr hb
    rw [add_mul,mul_right_comm (1/|b|),div_mul_cancel₀ _ hb'.ne']
    linarith [har_L hn hp,mul_le_mul_of_nonneg_right hn' hb'.le,
      le_mul_of_one_le_left (by positivity : 0 ≤ |b| *(P:ℝ)) hx]
  calc
    _ ≤ (2*((4*|b| *n+3) * (2*n + 1/|b| *har n))) * (2*|b| *P^2) :=
      mul_le_mul (weyl_raw hb) (by linarith) (by linarith) (by positivity)
    _ = 4*(P:ℝ)^2*(4*|b| *n+3)*((2*n+1/|b| *har n)*|b|) := by ring
    _ ≤ 4*(P:ℝ)^2*(20*(1+|b| *P))*(10*L P*(1+|b| *P)) := by gcongr
    _ = 800*(P:ℝ)^2*L P*(1+|b| *P)^2 := by ring
    _ ≤ 800*(P:ℝ)^2*(L P)^2*(1+|b| *P)^2 := by gcongr; nlinarith
    _ ≤ _ := by
      rw [mul_pow,mul_pow,mul_pow]
      gcongr; norm_num

def amp (P : ℕ) (T : ℝ) := 32*P*L P/√T

lemma amp_pos (hp : 0 < P) (ht : 0 < T) : 0 < amp P T :=
  div_pos (by have := L_one hp; have hl : 0 < L P := (by linarith); positivity) (sqrt_pos.2 ht)

lemma weyl (hp : 0 < P) (hn : n ≤ 5*P) (ht : 0 < T) (hs : T ≤ 1+|b| *P^2) :
    ‖pulse b θ r n‖ ≤ amp P T * (1+|b| *P) := by
  have hx := L_one hp
  have hxy : 0 ≤ L P := by linarith
  have hn' : (n:ℝ) ≤ 5*P := by exact_mod_cast hn
  rw [amp,div_mul_eq_mul_div,le_div_iff₀ (sqrt_pos.2 ht)]
  rcases le_or_gt T 2 with h|h
  · have he : √T ≤ 2 := by nlinarith [sq_sqrt ht.le]
    calc
      _ ≤ (5*P:ℝ) * 2 := mul_le_mul ((pulse_trivial b θ r n).trans hn') he
        (sqrt_nonneg _) (by positivity)
      _ ≤ 32*(P:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) P]
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) hx).trans
        (le_mul_of_one_le_right (by positivity) (by simp; positivity))
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt ht.le]
    exact weyl_big hp hn h hs

#print axioms weyl
end
end FourSelmer.Arc
