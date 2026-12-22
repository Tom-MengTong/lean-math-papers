import ITMake
import MSCharge
import QBridge

/-! The weighted comparison for any two statistics agreeing with the
actual marked dimensions on retained rows. The adapter only carries indices. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick

theorem intrinsic_score {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A)
    (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      (∀ p ∈ P, X ≤ A*affineValue l k p) →
      ∀ (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool),
      ∀ x : ℕ → ℕ → ℕ × ℕ, Reports τ σ ν l k P Q (n+1) h x →
      labeledGap P (twists (n+1) Q) 0 l k (width l k) (fun p D => indexCode (x p D))
        (C/(log X)^r * ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  obtain ⟨K,_,hK⟩ := Arc.Expand.estimate
  have e : A ≤ max A K := le_max_left _ _
  obtain ⟨C,hC,H⟩ := from_diagram hb hk hu (hA.trans e) (hK _ (le_max_right _ _)) r
  obtain ⟨U,hU,F⟩ := Diag.honest_charge hb hk hu hA r
  refine ⟨C+U,add_pos hC hU,?_⟩
  let M := 8 * ∏ b ∈ B, b
  let _ : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,F,range_eventually hk hu hA,eventually_gt_atTop (A*M),
    (height_tends hk).eventually (eventually_ge_atTop M)] with X h f z hx hM
  intro v Q n hn P l k a u low low' τ σ ν x R
  obtain ⟨ha',hu'⟩ := extend_sample e z.hx a u
  have d := scope z a u low (Q:=Q) rfl
  have old := Place.supported_old hb u hM (Q:=Q) rfl
  have s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m) :=
    fun _ hm _ hp => row_size hb z d u hx hp (low _ hp) (low' _ hp) hm hn
  have lk : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, LinkedRow l k p m := by
    intro m hm p hp S ok
    have hl : l ≠ 0 := fun e => (s _ hm _ hp).lp (by rw [e]; exact dvd_zero _)
    exact linked_row hb u hM rfl d hl hm hp ok
  obtain ⟨D,T,recD⟩ := Reports.realize d old s lk R
  have high : ∀ p ∈ P, 1 < affineValue l k p :=
    fun p hp => Nat.nonempty_primeFactors.mp (card_pos.mp
      (Diag.width_pos hA (lt_of_le_of_lt (le_mul_of_one_le_right (by linarith)
        (by exact_mod_cast (modulus_conditions hb).1)) hx) low' p hp))
  have cmp := h n hn P l k ha' hu'
    (fun p hp => (low p hp).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)))
    high D (fun p D => indexCode (x p D)) _ _ (T.diagram d old) recD
  have err := f n hn P l k a u low low' ν D T
  intro t ht α w hα hw
  refine (cmp t ht α w hα hw).trans ?_
  rw [add_div]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl err) (by positivity)

#print axioms intrinsic_score
end FourSelmer.Pick
