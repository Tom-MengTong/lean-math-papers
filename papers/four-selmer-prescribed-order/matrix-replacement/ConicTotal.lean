import LabelScale
import LabelBoxes

/-! Volume budgets, including the factor in the conic mass bound.
The denominators of a lifted point and the factors D* are fixed
before the moving prime is chosen. -/
open Finset Real
namespace FourSelmer.NormGrid
noncomputable section
variable {Γ Θ : Type} [Fintype Γ] {h j : ℕ} {Y : ℝ} {L : Finset Θ}

lemma harmonic_cap (hh : 1 ≤ h) {D : ℕ} (hD : D ≤ h^2) :
    1+((D*h^2:ℕ):ℝ) ≤ cap h 2 := by
  have hd : (D:ℝ) ≤ (h:ℝ)^2 := by exact_mod_cast hD
  have hm := mul_le_mul_of_nonneg_right hd (sq_nonneg (h:ℝ))
  have ht : 1+(h:ℝ)^2 ≤ cap h 1 := by
    unfold cap; rw [one_mul,add_comm]; exact add_one_le_exp _
  have hh1 : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hp := pow_le_pow_left₀ (by positivity) ht 2
  rw [cap_pow,show ((2:ℕ):ℝ)*1=2 by norm_num] at hp
  push_cast
  exact le_trans (by nlinarith) hp

theorem w_total (hh : 1 ≤ h) (hy : 0 ≤ Y)
    (hl : (L.card:ℝ) ≤ cap h 171) (hj : 1+(j:ℝ) ≤ cap h 2)
    (lab : Γ → Θ) (z u : Γ → ℕ) (s : Γ → Bool)
    (hs : ∀ i, lab i ∈ L) (hz : ∀ i, z i ∈ Ioc 0 (ceiling h))
    (hu : ∀ i, u i ∈ Ioc 0 (2^j))
    (hk : Function.Injective fun i => (lab i,z i,u i,s i))
    (f : Γ → ℝ) (hf : ∀ i, f i ≤ Y * cap h 81 / clean (u i) (z i)) :
    (∑ i, f i) * (2 * exp (√(h:ℝ))) ≤ Y * cap h 425 := by
  have hn := w_area lab z u s hs hz hu hk f (mul_nonneg hy (cap_pos _ _).le) hf
  apply (mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ 2*exp (√(h:ℝ)))).trans
  have hc := ceiling_le h
  have h1 := cap_two hh
  have h2 := cap_sqrt hh
  have h3 := cap_pos h 81
  have h4 := cap_pos h 1
  have h5 := cap_pos h 171
  have h6 := cap_pos h 2
  calc
    _ ≤ cap h 171 * (cap h 81)^2 * cap h 2 * cap h 1 *
        (Y * cap h 81) * (cap h 1 * cap h 1) := by gcongr
    _ = Y * (cap h 171 * (cap h 81)^2 * cap h 2 * cap h 1 * cap h 81 *
        cap h 1 * cap h 1) := by ring
    _ ≤ _ := by
      simp only [cap_pow,cap_mul]
      exact mul_le_mul_of_nonneg_left (cap_mono h (by norm_num)) hy

theorem y_total (hh : 1 ≤ h) (hy : 0 ≤ Y)
    (hl : (L.card:ℝ) ≤ cap h 171)
    (lab : Γ → Θ) (z d : Γ → ℕ)
    (hs : ∀ i, lab i ∈ L) (hz : ∀ i, z i ∈ Ioc 0 (ceiling h))
    (hd : ∀ i, d i ∈ Ioc 0 (ceiling h))
    (hk : Function.Injective fun i => (lab i,z i,d i))
    (f : Γ → ℝ) (hf : ∀ i, f i ≤ Y * cap h 81) :
    (∑ i, f i) * (2 * exp (√(h:ℝ))) ≤ Y * cap h 425 := by
  have h0 := cap_pos h 333
  have hc : (Fintype.card Γ:ℝ) ≤ cap h 333 := by
    have hn : (Fintype.card Γ:ℝ) ≤ L.card * (ceiling h : ℝ)^2 :=
      by exact_mod_cast y_card lab z d hs hz hd hk
    apply hn.trans
    have hp := cap_pos h 171
    refine (mul_le_mul hl (pow_le_pow_left₀ (Nat.cast_nonneg _) (ceiling_le h) 2)
      (by positivity) hp.le).trans_eq ?_
    rw [cap_pow,cap_mul]; norm_num
  have hn := (sum_le_sum (s:=univ) fun i _ => hf i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hn
  apply (mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ 2*exp (√(h:ℝ)))).trans
  have h1 := cap_two hh
  have h2 := cap_sqrt hh
  have h3 := cap_pos h 81
  have h4 := cap_pos h 1
  calc
    _ ≤ cap h 333 * (Y * cap h 81) * (cap h 1 * cap h 1) := by gcongr
    _ = Y * (cap h 333 * cap h 81 * cap h 1 * cap h 1) := by ring
    _ ≤ _ := by
      simp only [cap_mul]
      exact mul_le_mul_of_nonneg_left (cap_mono h (by norm_num)) hy

#print axioms w_total
#print axioms y_total
end
end FourSelmer.NormGrid
