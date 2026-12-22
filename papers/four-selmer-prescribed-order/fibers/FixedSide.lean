import FiberSupport
import WindowType

open Finset FourSelmer.Signs FourSelmer.Sample
noncomputable section
namespace FourSelmer.Fibers
variable {I J : Type} {P P' : Finset I} {D D' : Finset J}
  {x : I → J → Row} {t : I → J → ℕ} {h : ℕ} {C : ℝ}

def fixedTest (x : I → J → Row) (t : I → J → ℕ) (h : ℕ) (u : ℕ → ℕ → ℂ)
    (i : I) (j : J) :=
  u (x i j).r (2^(x i j).j) - target h (t i j) u

def groupGap (P : Finset I) (D : Finset J) (x : I → J → Row)
    (t : I → J → ℕ) (h : ℕ) (C : ℝ) :=
  ∀ u : ℕ → ℕ → ℂ, (∀ r n, ‖u r n‖ ≤ 1) → weighted P D (fixedTest x t h u) C

theorem groupGap.flip (hg : groupGap P D x t h C) :
    groupGap D P (fun j i => x i j) (fun j i => t i j) h C :=
  fun u hu => (hg u hu).flip

theorem groupGap.fixed (hg : groupGap P D x t h C) (hp : P' ⊆ P) (hd : D' ⊆ D)
    (hc : 0 ≤ C) (ε : ℝ) :
    ∃ bad : Finset I, bad ⊆ P' ∧ (bad.card:ℝ)*ε ≤ (((4*h+2:ℕ)^2:ℕ)+1:ℝ)*C ∧
      ∀ i ∈ P', i ∉ bad → ∀ u : ℕ → ℕ → ℂ, (∀ r n, ‖u r n‖ ≤ 1) →
        ‖∑ j ∈ D', fixedTest x t h u i j‖ ≤ ε := by
  let p (i : I) (j : J) := ((x i j).r,(2:ℕ)^(x i j).j)
  let b (i : I) (j : J) := atom h (t i j)
  have he (f : ℕ × ℕ → ℂ) (i : I) (j : J) :
      defect (support h) p b f i j = fixedTest x t h (fun r n => f (r,n)) i j := by
    unfold defect b
    rw [atom_sum]
    rfl
  have hv : uniform P D (support h) p b C := by
    intro f hf
    simp_rw [show defect (support h) p b f = fixedTest x t h (fun r n => f (r,n))
      from funext fun i => funext fun j => he f i j]
    exact hg _ (fun r n => hf (r,n))
  obtain ⟨bad,hs,hb,ht⟩ := hv.fibers hp hd ε
  refine ⟨bad,hs,hb.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr (support_bound h)) _) hc),?_⟩
  intro i hi hn u hu
  have hz := ht i hi hn (fun z => u z.1 z.2) (fun z => hu _ _)
  simpa only [he] using hz
#print axioms groupGap.fixed
end FourSelmer.Fibers
