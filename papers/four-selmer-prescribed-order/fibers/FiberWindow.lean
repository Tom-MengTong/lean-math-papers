import FiberMean
open Finset FourSelmer.Signs FourSelmer.Flip FourSelmer.Sample
noncomputable section
namespace FourSelmer.Fibers
variable {I J : Type} {P P' : Finset I} {D D' : Finset J}
  {x : I → J → Row} {t : I → J → ℕ} {h : ℕ} {C : ℝ}

def windowConclusion {A : Type} [Fintype A] (y : A → Row) (w : A → ℝ) (v : A → ℕ)
    (h : ℕ) (ξ : ℝ) :=
  ∀ m N R : ℕ, 3 ≤ N → N ≤ 2*m → 0 < h → R ≤ h →
    2*h+N ≤ 2*m+R → (∀ i, 2*m+v i-1 ≤ 2*h+R) → 2*N*drift h R ≤ 1 →
    let g := anchor h m w v
    let s := ∑ i, if (y i).order = 4^(m+1) then w i else 0
    let ε := ξ + sliceError m N (2*(2*drift h R*g))
    ε < 2*g →
    |s-2*g| ≤ ε ∧ 0 < s ∧
    Summable (fun j => |hist m w y j/s - mu j|) ∧
    (∑' j, |hist m w y j/s - mu j|) ≤ 2*ε/(2*g-ε) ∧
    |rankMass m w y/s - rho/2| ≤ 2*ε/(2*g-ε)

/-- The exceptional rows are chosen before all order and cutoff parameters. -/
theorem groupGap.windows (hg : groupGap P D x t h C) (hp : P' ⊆ P) (hd : D' ⊆ D)
    (hc : 0 ≤ C) (ε : ℝ)
    (hx : ∀ i ∈ P', ∀ j ∈ D', (x i j).valid)
    (ht : ∀ i ∈ P', ∀ j ∈ D', 1 ≤ t i j) :
    ∃ bad : Finset I, bad ⊆ P' ∧ (bad.card:ℝ)*ε ≤ (((4*h+2:ℕ)^2:ℕ)+1:ℝ)*C ∧
      ∀ i ∈ P', i ∉ bad →
        windowConclusion (fun j : ↥D' => x i j) (mass D') (fun j : ↥D' => t i j) h (ε/D'.card) := by
  obtain ⟨bad,hs,hb,hv⟩ := hg.fixed hp hd hc ε
  refine ⟨bad,hs,hb,?_⟩
  intro i hi hn m N R hN hm hh hR lo hu he g s e hsmall
  exact window_type (x:=fun j : ↥D' => x i j) (t:=fun j : ↥D' => t i j)
    (fun j => hx i hi j j.property) (fun j => ht i hi j j.property)
    (fiber_mean (hv i hi hn)) hN hm (fun j => by unfold mass; positivity)
    (mass_sum D') hh hR lo hu he hsmall
#print axioms groupGap.windows
end FourSelmer.Fibers
