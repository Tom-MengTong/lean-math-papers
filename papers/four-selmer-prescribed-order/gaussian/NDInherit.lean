import NDRectangle
import NDSubset
open Real Finset FourSelmer.Fibers FourSelmer.Sample
noncomputable section
namespace FourSelmer.Gaussian

/-- All rectangles. Each one has its own two exceptional sets, uniform in
the prescribed order in the central range. -/
def Everywhere (A u v d X : ℝ) (h : ℕ) (P D : Finset ℕ)
    (x : ℕ → ℕ → Row) (t : ℕ → ℕ) : Prop :=
  ∀ S T, Thick X u P S → Thick X v D T →
    LocalOrder A h S T x t (1/(log X)^d)

def needed (A u v d : ℝ) := allowance A (exponent d+1) + (exponent u + exponent v)

variable {P D : Finset ℕ} {h : ℕ} {A u v d X C : ℝ}
  {x : ℕ → ℕ → Row} {t : ℕ → ℕ}

theorem inherit_order (H : Accurate A h) (K : Comparable h X)
    (hu : 0 ≤ u) (hw : 0 ≤ v) (he : 0 ≤ d) (hp : 0 < P.card) (hd : 0 < D.card)
    (hv : ∀ i ∈ P, ∀ j ∈ D, (x i j).valid) (ht : ∀ i ∈ P, 1 ≤ t i)
    (gap : groupGap P D x (fun i _ => t i) h C) (hc : 0 ≤ C)
    (cost : C ≤ box h (needed A u v d) P.card D.card)
    (exc : ((badLabels h P t).card:ℝ) ≤ saving h (needed A u v d)*P.card) :
    Everywhere A u v d X h P D x t := by
  intro S T l r
  let n := exponent d+1
  have a := (l.compare K hu)
  have b := (r.compare K hw)
  have w : C ≤ box h (allowance A n) S.card T.card :=
    cost.trans (cut_box K.pos a b (by positivity) (by positivity))
  have y : goal A+n+exponent u ≤ needed A u v d := by unfold needed allowance n; omega
  have z := l.bad K hu (exc.trans (mul_le_mul_of_nonneg_right
    (saving_down H.pos y) (by positivity)))
  exact local_order H K.big l.1 r.1 (l.pos K hp) (r.pos K hd) hv ht gap hc w z (K.exceptions he)

theorem Everywhere.total (w : Everywhere A u v d X h P D x t) (K : Comparable h X)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : LocalLaw A h (P ×ˢ D) (fun y => x y.1 y.2) (fun y => t y.1) :=
  (w P D (thick_full K hu _) (thick_full K hv _)).full

#print axioms inherit_order
end FourSelmer.Gaussian
