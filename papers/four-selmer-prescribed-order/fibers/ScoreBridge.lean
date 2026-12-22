import RemoveCRT
import RectangleWindow
open Finset FourSelmer.Sample FourSelmer.Signs
noncomputable section
namespace FourSelmer.Fibers

def actualGap (P D : Finset ℕ) (a : ℕ) (l k : ℤ) (t : ℕ → ℕ)
    (x : ℕ → ℕ → Row) (C : ℝ) :=
  ∀ u : ℕ → ℕ → ℂ, (∀ r n, ‖u r n‖ ≤ 1) →
    weighted P D (fun i d => u (x i d).r (2^(x i d).j) -
      test (t i) u (scoreAt l k d (a+i))) C

theorem combine {P D : Finset ℕ} {a h : ℕ} {l k : ℤ} {t : ℕ → ℕ}
    {x : ℕ → ℕ → Row} {C E : ℝ} (ha : actualGap P D a l k t x C)
    (he : ∀ α w : ℕ → ℂ, ∀ u : ℕ → ℕ → ℂ, (∀ i ∈ P, ‖α i‖ ≤ 1) →
      (∀ d ∈ D, ‖w d‖ ≤ 1) → (∀ r n, ‖u r n‖ ≤ 1) →
      ‖gap P D a h l k t α w (fun _ => u)‖ ≤ E) :
    groupGap P D x (fun i _ => t i) h (C+E) := by
  intro u hu α w hα hw
  have hv := (norm_add_le _ _).trans (add_le_add (ha u hu α w hα hw) (he α w u hα hw hu))
  unfold gap at hv
  simp_rw [←sum_add_distrib,←mul_add,←sum_add_distrib,←mul_add,sub_add_sub_cancel] at hv
  exact hv

#print axioms combine
end FourSelmer.Fibers
