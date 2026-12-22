import RMWidth
/-! Remove the residue score uniformly in the changing affine offset.
The width label remains in the test. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
  FourSelmer.Signs
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

theorem score_to_binomial {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let D := twists (2*h) (window (classes M B) h)
      0 < D.card ∧ ∀ (P : Finset ℕ) (l k : ℤ), AffineSample B P l k A X →
      Supported B l k A X →
      ∀ (α w : ℕ → ℂ) (u : Test),
        (∀ i ∈ P, ‖α i‖ ≤ 1) → (∀ d ∈ D, ‖w d‖ ≤ 1) → bounded u →
        ‖gap P D 0 h l k (width l k) α w u‖ ≤ C / (log X)^r * ((P.card:ℝ)*D.card) := by
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  have hd : 8 ∣ M := dvd_mul_right 8 _
  have ha := classes_allowed hd B
  obtain ⟨K,hK,H⟩ := Period.remove_residues ha ⟨1,class_one hd B⟩ hk hu
    (show 1 ≤ A+5 by linarith) r
  let C := logCost 20 (4/κ) ⌈r⌉₊
  have hc : 0 < C := by unfold C logCost; positivity
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop A,eventually_ge_atTop (exp 1),
    (height_tends hk).eventually (eventually_ge_atTop (1:ℕ))] with X hX he hx hh
  intro h D
  refine ⟨hX.1,?_⟩
  intro P l k a u α w t hα hw hf
  obtain ⟨N,T,hp,hn,hs,ht,hit⟩ := ranges a he hA hx
  have hmean := hX.2 P T 0 N hp hn hs ht _ hit α w (table l k t) hα hw
    (fun j _ d _ x => TestLaw.model_norm _ _ (hf j _))
  have hpos : 0 < cutoff h/2 := by unfold cutoff; positivity
  have h0 := split_gap (ha.pool h) hpos (coefficients u) P 0 (width l k) α w t hα hw hf
  have cp : 0 < (P.card:ℝ) := by
    by_contra! hc'
    have hz := a.size
    rw [le_antisymm hc' (Nat.cast_nonneg _),mul_zero] at hz
    exact ((exp_pos _).trans_le hx).not_ge hz
  have cd : 0 < (D.card:ℝ) := Nat.cast_pos.mpr hX.1
  have hmul := mul_pos cp cd
  rw [add_div,add_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ ((div_le_iff₀ hmul).mp hmean))
  exact h0.trans ((mul_le_mul_of_nonneg_left (crt_cost hk hu hx r hh) hmul.le).trans_eq
    (mul_comm _ _))

#print axioms score_to_binomial
end FourSelmer.Pick
