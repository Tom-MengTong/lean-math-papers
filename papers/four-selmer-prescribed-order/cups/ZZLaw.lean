import ZZFibre
import ITWeighted
import ZTRank
import FNSample

/-! Section 2 under precisely the local spanning hypothesis (L). The weighted replacement estimate on the actual Selmer row.
Every row has the stated group type, including discarded rows.
All geometric and cohomological comparison inputs are discharged. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

theorem general_law {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (s : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      let D := twists (2*h) Q
      ∀ (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool),
      HypothesisL τ σ ν l k P Q (2*h) →
      let x := realRow (rational τ σ) ν l k
      let t := width l k
      (∀ p ∈ P, ∀ d ∈ D, GroupStatement (x p d)) ∧
      0 < P.card ∧ 0 < D.card ∧ ∀ (α w : ℕ → ℂ) (u : Test),
        (∀ p ∈ P, ‖α p‖ ≤ 1) → (∀ d ∈ D, ‖w d‖ ≤ 1) → bounded u →
        ‖∑ p ∈ P, α p * ∑ d ∈ D, w d *
          (u (t p) (x p d).r (x p d).j - starMean h (t p) u)‖ /
          ((P.card:ℝ)*D.card) ≤ C/(log X)^s := by
  obtain ⟨C,hC,H⟩ := label_replacement hb hk hu hA s
  refine ⟨C,hC,?_⟩
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,true_fibres hb hk hu hA,full_rows hb hk hu hA,
    range_eventually hk hu hA,eventually_gt_atTop (A*M)] with X e r f z hx
  intro h Q D P l k a u low low' τ σ ν L x
  have b := scope z a u low (Q:=Q) rfl
  have S : ∀ m ∈ tuples (2*h) Q, ∀ p ∈ P, RowSize l k p (twist m) :=
    fun _ hm _ hp => row_size hb z b u hx hp (low _ hp) (low' _ hp) hm rfl
  have T := r P l k a u low low' τ σ ν L
  obtain ⟨G,R⟩ := f P l k a u low low' τ σ ν L
  have w := (FibreTests.reports T S G R).1
  have disc := e P l k a u low low' τ σ ν _ w
  refine ⟨?_,?_⟩
  · intro p hp d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    have t := S _ hm _ hp
    exact ⟨(t.structured ν τ σ).1,Split.all_parity t ν τ σ,t.actual ν τ σ⟩
  obtain ⟨hp,hd,U⟩ := disc
  refine ⟨hp,hd,?_⟩
  intro α w u hα hw hu
  have g := U α w u hα hw hu
  dsimp only at g
  exact g

#print axioms general_law
end FourSelmer.Pick
