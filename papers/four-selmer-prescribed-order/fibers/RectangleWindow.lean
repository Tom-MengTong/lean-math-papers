import FiberWindow
open Finset FourSelmer.Signs FourSelmer.Flip FourSelmer.Sample
noncomputable section
namespace FourSelmer.Fibers
variable {I J : Type} {P P' : Finset I} {D D' : Finset J}
  {x : I → J → Row} {t : I → J → ℕ} {h : ℕ} {C : ℝ}

theorem groupGap.rectangle (hg : groupGap P D x t h C) (hp : P' ⊆ P) (hd : D' ⊆ D)
    (hx : ∀ i ∈ P', ∀ j ∈ D', (x i j).valid)
    (ht : ∀ i ∈ P', ∀ j ∈ D', 1 ≤ t i j) :
    windowConclusion (fun y : ↥(P' ×ˢ D') => x y.val.1 y.val.2)
      (mass (P' ×ˢ D')) (fun y => t y.val.1 y.val.2) h (C/(P'.card*D'.card:ℝ)) := by
  let A := P' ×ˢ D'
  let X (_ : Unit) (y : I × J) := x y.1 y.2
  let T (_ : Unit) (y : I × J) := t y.1 y.2
  have hv (u : ℕ → ℕ → ℂ) (hu : ∀ r n, ‖u r n‖ ≤ 1) :
      ‖∑ y ∈ A, fixedTest X T h u () y‖ ≤ C := by
    rw [sum_product]
    exact (norm_sum_le _ _).trans ((hg u hu).rows hp hd)
  intro m N R hN hm hh hR lo hi he g s e hsmall
  have ha : (P'.card*D'.card:ℝ) = (A.card:ℝ) := by simp [A]
  have hw := fiber_mean hv
  rw [←ha] at hw
  exact window_type (x:=fun y : ↥A => X () y.val) (t:=fun y : ↥A => T () y.val)
    (fun y => hx _ (mem_product.mp y.property).1 _ (mem_product.mp y.property).2)
    (fun y => ht _ (mem_product.mp y.property).1 _ (mem_product.mp y.property).2)
    hw hN hm (fun j => by unfold mass; positivity)
    (mass_sum A) hh hR lo hi he hsmall
#print axioms groupGap.rectangle
end FourSelmer.Fibers
