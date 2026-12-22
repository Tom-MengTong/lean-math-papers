import NHConsequences
import NFResults

/-! A moving order, with actual curves on both sides. The arithmetic
bounds for the samples are separately available without the two
external inputs in the natural family. -/
open Finset Filter Topology FourSelmer.Twist FourSelmer.Compare FourSelmer.Pick
open FourSelmer.Gaussian FourSelmer.Fibers FourSelmer.Sample FourSelmer.Natural
open FourSelmer.Smith
noncomputable section
namespace FourSelmer.Completions

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {κ c R X Y : ℝ} {m r : ℕ}

def attained (W : WeierstrassCurve ℚ) (r : ℕ) (κ X Y : ℝ) (m : ℕ) : Prop :=
  (∃ i ∈ Smith.plane r κ X, (Pick.model false 1 2 i.1 i.2).IsElliptic ∧
    Nat.card (Tower.S (Pick.model false 1 2 i.1 i.2) 4) = 4^(m+1)) ∧
  ∀ sf : Bool, ∃ d : ℤ, (d ≠ 0 ∧ (d.natAbs:ℝ) ≤ Y) ∧
    (sf = true → Squarefree d) ∧ Nat.card (Tower.S (Twist.family W d) 4) = 4^(m+1)

omit [W.IsElliptic] in
theorem on_groups (a : Realized W finiteChoice realChoice r κ X Y m) :
    attained W r κ X Y m := by
  obtain ⟨⟨i,u,b,v⟩,q⟩ := a
  refine ⟨⟨i,u,b,?_⟩,q⟩
  unfold Smith.pair at v
  rw [identify, on_curve b] at v
  exact v

def distance (W : WeierstrassCurve ℚ) [W.IsElliptic] (r : ℕ) (κ X Y : ℝ) (m : ℕ) (sf : Bool) :=
  V W sf Y m (mass (Smith.plane r κ X)) (fun i => canonical false 1 2 i.val.1 i.val.2)

def Contrast (W : WeierstrassCurve ℚ) [W.IsElliptic] (r : ℕ) (κ : ℝ)
    (Y : ℝ → ℝ) (n : ℝ → ℕ) : Prop :=
  (∀ᶠ X : ℝ in atTop, attained W r κ X (Y X) (n X)) ∧
  ∀ sf : ℝ → Bool,
    Tendsto (fun X => distance W r κ X (Y X) (n X) (sf X)) atTop (𝓝 1)

theorem compare (e : Smith.Conclusion W c) (a : 0 ≤ R) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ))
    (Y : ℝ → ℝ) (n : ℝ → ℕ) (u : Tendsto Y atTop atTop)
    (v : ∀ᶠ X in atTop, allowed c (Y X) (n X) ∧ centralOrder R (height κ X) (n X)) :
    Contrast W r κ Y n := by
  constructor
  · obtain ⟨L,x⟩ := e.extend a zero_lt_one
    have g : Smith.Range W c R 1 L := ⟨e,a,x⟩
    filter_upwards [g.plane hc hk hu,u.eventually (eventually_ge_atTop L),
      u.eventually (eventually_ge_atTop 0),v] with X f t y q
    have p := f finiteChoice realChoice
    exact on_groups (on_plane p q.2 y (p.uniform _ q.2 _ t q.1))
  intro sf
  simpa only [distance,distTV,Smith.pair,identify] using
    (moving e a hc hk hu finiteChoice realChoice Y n sf u v)

theorem joint (h : Good W) (a : First W) (b : SecondEstimate W) :
    ∃ c, Smith.Conclusion W c ∧
      (∀ R ε, 0 ≤ R → 0 < ε → ∃ L, Smith.Range W c R ε L) ∧
      ∀ (r : ℕ) (κ : ℝ), (r=3 ∨ r=5) → 0 < κ → κ ≤ (10:ℝ)^(-6:ℤ) →
      Contrast W r κ (fun X => high (height κ X)) (height κ) ∧
      ∀ (R : ℝ) (Y : ℝ → ℝ) (n : ℝ → ℕ), 0 ≤ R → Tendsto Y atTop atTop →
        (∀ᶠ X in atTop, allowed c (Y X) (n X) ∧ centralOrder R (height κ X) (n X)) →
          Contrast W r κ Y n := by
  obtain ⟨c,e,t,_⟩ := Smith.results h a b
  refine ⟨c,e,t,fun r κ hr hk hu => ⟨?_,fun _ Y n hR => compare e hR hr hk hu Y n⟩⟩
  refine compare e (le_refl 0) hr hk hu _ _ (high_tends.comp (height_tends hk)) ?_
  filter_upwards [(height_tends hk).eventually (cover e.pos (le_refl 0))] with X z
  exact ⟨z _ (high_exact _).ge _ (Smith.self _),Smith.self _⟩

#print axioms FourSelmer.Completions.fixed
#print axioms FourSelmer.Completions.center
#print axioms FourSelmer.Completions.powers
#print axioms FourSelmer.Completions.gap_two
#print axioms joint
end FourSelmer.Completions
