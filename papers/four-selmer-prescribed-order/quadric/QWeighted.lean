import QClassMean
import QAbelExchange

/-! Compatible classes of any good squarefree modulus, for any
fixed complex C¹ product weight on the box. The error constant is
independent of all parameters except the weight and epsilon. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Smooth
open Expand Census
noncomputable section

def mainTerm (F : Form) (w : Weight) (R : ℕ) [NeZero R] :=
  ∑ j ∈ mesh F.P, coefficient w F.P j * (mean (piece F j) R:ℂ)

theorem weighted {w : Weight} (hw : Regular w) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ F : Form, (whole F).Size → ∀ R : ℕ, ∀ [NeZero R], (whole F).reg R →
      ‖mainTerm F w R‖ ≤ C * major (whole F) R ∧
      ∀ s : Vec4 R, (whole F).good s →
        ‖total F w s - mainTerm F w R‖ ≤ K * rectScale ε (whole F) R := by
  obtain ⟨C,hC,h⟩ := cost hw
  refine ⟨C,hC,fun ε e => ?_⟩
  obtain ⟨A,a,b⟩ := bound_rectangles e
  refine ⟨C*A,by positivity,fun F u R _ hr => ?_⟩
  have H : 2 ≤ F.P := u.big
  have L := h F.P (by omega)
  have t : 0 ≤ major (whole F) R := by
    have p : (2:ℝ) ≤ (whole F).P := by exact_mod_cast H
    have v := log_nonneg (show (1:ℝ) ≤ 2*(whole F).P by linarith)
    unfold major
    positivity
  constructor
  · refine evaluate L t (fun j hj => ?_)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (b (piece F j) (piece_size u hj) R hr).1
  intro s hs
  rw [exchange, mainTerm, ←sum_sub_distrib, mul_assoc]
  simp_rw [←mul_sub]
  have q : 0 ≤ A * rectScale ε (whole F) R := by unfold rectScale; positivity
  refine evaluate L q (fun j hj => ?_)
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (b (piece F j) (piece_size u hj) R hr).2 s hs

#print axioms weighted
end
end FourSelmer.Arc.Smooth
