import QTrimmed
/-! The grid-size factor is linear, not a logarithm of the mesh. Group
the offsets by blocks of N before taking the harmonic sum. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Farey
noncomputable section
variable {P N : ℕ} {G : Rect}

lemma offset_band (h : G.Size) (hn : 0 < N) (l : Den G.P) {j : ℕ}
    (hj : j ∈ range (N*G.P/l.val)) (b : Bool) :
    Band G.P G.D l.val (offset (N*G.P^2) j b) := by
  refine ⟨h.c.1.trans h.c.2,den_le l,?_⟩
  have hp := (den_pos l).trans_le (den_le l)
  have ht : (j+1)*l.val ≤ N*G.P :=
    (Nat.le_div_iff_mul_le (den_pos l)).mp (mem_range.mp hj)
  have hl : ((j:ℝ)+1)*l.val ≤ N*(G.P:ℝ) := by exact_mod_cast ht
  have hb : |offset (N*G.P^2) j b| ≤ ((j:ℝ)+1)/(N*G.P^2:ℕ) := by
    unfold offset

    split
    · rw [abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (N*G.P^2:ℕ))]
    · rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ j),abs_of_nonneg (by positivity)]
      gcongr; linarith
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity))
  push_cast
  field_simp
  exact hl

lemma blocks (f : ℕ → ℝ) (N P : ℕ)
    (hf : ∀ t j : ℕ, j < N → f (N*t+j) ≤ ((t:ℝ)+1)⁻¹) :
    ∑ j ∈ range (N*P), f j ≤ N * har P := by
  induction P with
  | zero => simp [har]
  | succ p ih =>
    rw [Nat.mul_succ,sum_range_add,har,sum_range_succ,mul_add]
    refine add_le_add ih ?_
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range N) (fun j hj => hf p j (mem_range.mp hj))

lemma scale_offset (hn : 0 < N) (hp : 0 < P) (b : Bool) (t j : ℕ) :
    (T P (offset (N*P^2) (N*t+j) b))⁻¹ ≤ ((t:ℝ)+1)⁻¹ := by
  apply inv_anti₀ (by positivity : 0 < (t:ℝ)+1)
  rw [T,offset]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,abs_of_nonneg (by positivity :
      (0:ℝ) ≤ ((N*t+j:ℕ):ℝ)/((N*P^2:ℕ):ℝ))]
    push_cast
    field_simp
    linarith
  · simp only [↓reduceIte,abs_div,abs_neg,abs_of_nonneg (by positivity :
      (0:ℝ) ≤ ((N*t+j:ℕ):ℝ)+1),abs_of_nonneg (by positivity : (0:ℝ) ≤ (N*P^2:ℕ))]
    push_cast
    field_simp
    linarith

lemma offset_sum (hn : 0 < N) (l : Den P) (b : Bool) :
    ∑ j ∈ range (N*P/l.val), (T P (offset (N*P^2) j b))⁻¹ ≤ N * L P := by
  have hp := (den_pos l).trans_le (den_le l)
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_le_self (N*P) l.val))
    (fun _ _ _ => inv_nonneg.mpr (T_pos _ _).le)).trans
  exact (blocks _ _ _ (fun t j _ => scale_offset hn hp b t j)).trans
    (mul_le_mul_of_nonneg_left (har_L (by omega) hp) (by positivity))

#print axioms offset_band
#print axioms offset_sum
end
end FourSelmer.Arc.Farey
