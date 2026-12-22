import LawTV
import Mathlib.Analysis.SpecificLimits.Basic

open Finset Filter Topology
noncomputable section
namespace FourSelmer.Flip
local notation "q" => ((2:ℝ)⁻¹)
def prodLimit (f : ℕ → ℚ) : ℝ := ⨅ n, (f n : ℝ)
def rho : ℝ := prodLimit D / prodLimit E
def mu (j : ℕ) : ℝ := rho/2*q^j.choose 2 / (D j : ℝ)
def parityLaw (r j : ℕ) : ℝ := if j%2 = r%2 then 2*mu j else 0

lemma product_bounds (f : ℕ → ℚ) (h : f 0 = 1)
    (step : ∀ n, ∃ x : ℝ, 0 ≤ x ∧ x ≤ q^(n+1) ∧ (f (n+1):ℝ) = (f n:ℝ)*(1-x)) :
    (∀ n, 1/4 ≤ (f n:ℝ)) ∧ 1/4 ≤ prodLimit f ∧
    Tendsto (fun n => (f n:ℝ)) atTop (𝓝 (prodLimit f)) := by
  have hb (n : ℕ) : 1/4+q^(n+1) ≤ (f n:ℝ) := by
    induction n with
    | zero => norm_num [h]
    | succ n ih =>
      obtain ⟨x,hx,hq,he⟩ := step n
      cases n with
      | zero =>
        rw [he,h]; norm_num at hq ⊢; linarith
      | succ n =>
        have hv : q^(n+1+1) ≤ 1/4 := by
          rw [pow_succ, pow_succ]
          have : q^n ≤ 1 := pow_le_one₀ (by norm_num : 0 ≤ q) (by norm_num : q ≤ 1)
          linarith
        rw [he,pow_succ _ (n+1+1)]
        apply le_trans _ (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-x by linarith))
        nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ q^(n+1+1) by positivity),
          mul_le_mul_of_nonneg_left hv (show 0 ≤ q^(n+1+1) by positivity),
          show 0 ≤ q^(n+1+1) by positivity]
  have hl (n : ℕ) : 1/4 ≤ (f n:ℝ) := le_trans (le_add_of_nonneg_right (by positivity)) (hb n)
  have ha : Antitone (fun n => (f n:ℝ)) := by
    apply antitone_nat_of_succ_le
    intro n
    obtain ⟨x,hx,_,he⟩ := step n
    change (f (n+1):ℝ) ≤ (f n:ℝ)
    rw [he]
    nlinarith [hl n]
  exact ⟨hl, le_ciInf hl, tendsto_atTop_ciInf ha ⟨1/4, by rintro _ ⟨n,rfl⟩; exact hl n⟩⟩

theorem D_bounds : (∀ n, 1/4 ≤ (D n:ℝ)) ∧ 1/4 ≤ prodLimit D ∧
    Tendsto (fun n => (D n:ℝ)) atTop (𝓝 (prodLimit D)) := by
  apply product_bounds _ (by simp [D])
  intro n
  exact ⟨q^(n+1),by positivity,le_rfl,by simp [D,prod_range_succ]⟩

theorem E_bounds : (∀ n, 1/4 ≤ (E n:ℝ)) ∧ 1/4 ≤ prodLimit E ∧
    Tendsto (fun n => (E n:ℝ)) atTop (𝓝 (prodLimit E)) := by
  apply product_bounds _ (by simp [E])
  intro n
  exact ⟨(q^2)^(n+1),by positivity,pow_le_pow_left₀ (by positivity) (by norm_num) _,by simp [E,prod_range_succ]⟩

#print axioms D_bounds
#print axioms E_bounds
end FourSelmer.Flip
