import NDInherit
import ZZLaw

/-! The prescribed order theorem on the actual curves. In addition to the
full population we retain uniformity on dense subrectangles and control
both kinds of one-coordinate conditioning there. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Gaussian FourSelmer.Fibers
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

theorem general_order {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    {R u v d : ℝ} (hR : 0 ≤ R) (h1 : 0 ≤ u) (h2 : 0 ≤ v) (h3 : 0 ≤ d) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      let D := twists (2*h) Q
      ∀ (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool),
      HypothesisL τ σ ν l k P Q (2*h) →
      Everywhere R u v d X h P D (realRow (rational τ σ) ν l k) (width l k) := by
  let N := needed R u v d
  obtain ⟨C,hc,H⟩ := general_law hb hk hu hA ((N+1:ℕ):ℝ)
  filter_upwards [H,few_labels hk hu hA N,Gaussian.compatible hk hu,
    (height_tends hk).eventually (accurate hR),
    (tendsto_natCast_atTop_atTop.comp (height_tends hk)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop A] with X e small K W wt hx
  intro h Q D P l k a s lo lo' τ σ ν L
  obtain ⟨g,hp,hD,test⟩ := e P l k a s lo lo' τ σ ν L
  refine inherit_order W K h1 h2 h3 hp hD (fun p ep j ed => (g p ep j ed).2.2)
    (Gaussian.label_pos hx a hA lo') (C:=box h N P.card D.card) ?_
    (mul_nonneg (saving_pos K.pos _).le (by positivity)) le_rfl (small B P l k a)
  intro f hf α w ha hw
  have y := (test α w (fun _ r j => f r (2^j)) ha hw (fun _ r _ => hf r _)).trans
    (K.transfer hc.le wt N)
  exact (div_le_iff₀ (by positivity : 0 < (P.card:ℝ)*D.card)).mp y

#print axioms general_order
end FourSelmer.Pick
