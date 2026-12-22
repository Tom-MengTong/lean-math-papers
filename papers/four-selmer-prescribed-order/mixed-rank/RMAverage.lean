import RMWindow
/-! Passing to tests of the two dimensions, with the label retained.
The last step merely evaluates Nat.log 2 on powers of two. -/
open Finset Real FourSelmer.Signs FourSelmer.Chart FourSelmer.Fibers FourSelmer.Sample
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {l k : ℤ} {P D : Finset ℕ} {t : ℕ → ℕ} {x : ℕ → ℕ → Row} {h : ℕ} {C K : ℝ}

def lawGap (P D : Finset ℕ) (x : ℕ → ℕ → Row) (t : ℕ → ℕ) (h : ℕ) (C : ℝ) :=
  ∀ u : Test, bounded u → weighted P D (fun p d =>
    u (t p) (x p d).r (2^(x p d).j) - Signs.target h (t p) (u (t p))) C

lemma lawGap.groups (H : lawGap P D x t h C) :
    groupGap P D x (fun p _ => t p) h C :=
  fun u hu => H (fun _ => u) (fun _ => hu)

lemma lawGap.of_score (a : labeledGap P D 0 l k t x C)
    (b : ∀ (α w : ℕ → ℂ) (u : Test),
        (∀ i ∈ P, ‖α i‖ ≤ 1) → (∀ d ∈ D, ‖w d‖ ≤ 1) → bounded u →
        ‖gap P D 0 h l k t α w u‖ ≤ K) :
    lawGap P D x t h (C+K) := by
  intro u hu α w hα hw
  have hv := (norm_add_le _ _).trans (add_le_add (a u hu α w hα hw) (b α w u hα hw hu))
  unfold gap reference at hv
  simp_rw [←sum_add_distrib,←mul_add,←sum_add_distrib,←mul_add,sub_add_sub_cancel] at hv
  exact hv

/-- Binomial(4 h,1/2), then a uniform alternating matrix. -/
def starMean (h t : ℕ) (u : Test) :=
  ∑ b ∈ range (4*h+1), (prob (4*h) b:ℂ) *
    ∑ j ∈ range (b+1-t+1), (Flip.law (b+1-t) j:ℂ) * u t (b+1-t) j

lemma lawGap.dimensions (H : lawGap P D x t h C) (u : Test) (hu : bounded u) :
    weighted P D (fun p d =>
      u (t p) (x p d).r (x p d).j - starMean h (t p) u) C := by
  have a := H (fun s r n => u s r (Nat.log 2 n)) (fun _ _ _ => hu _ _ _)
  simp only [Nat.log_pow (by decide : 1 < 2),Signs.target,Signs.test,TestLaw.model,shifted] at a
  exact a

lemma lawGap.normalized (H : lawGap P D x t h (C*((P.card:ℝ)*D.card)))
    (hp : 0 < P.card) (hd : 0 < D.card) (α w : ℕ → ℂ) (u : Test)
    (hα : ∀ p ∈ P, ‖α p‖ ≤ 1) (hw : ∀ d ∈ D, ‖w d‖ ≤ 1) (hu : bounded u) :
    ‖∑ p ∈ P, α p * ∑ d ∈ D, w d *
      (u (t p) (x p d).r (x p d).j - starMean h (t p) u)‖ /
       ((P.card:ℝ)*D.card) ≤ C :=
  (div_le_iff₀ (by positivity)).mpr (H.dimensions u hu α w hα hw)

#print axioms lawGap.groups
#print axioms lawGap.of_score
#print axioms lawGap.dimensions
#print axioms lawGap.normalized
end FourSelmer.Pick
