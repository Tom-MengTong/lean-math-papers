import LabelsBoth
import LabelsY
import LabelsW

/-! Pass from pointwise evaluations and individual integer estimates
to a uniform, split-weighted replacement error. No aggregate lifting,
symbol moments, or per-label volume inequalities are assumed. -/
open FourSelmer.NormGrid
open Finset Real Filter FourSelmer.Replace FourSelmer.Sample
noncomputable section
namespace FourSelmer.Chart
variable {n h : ℕ} {X Y C0 : ℝ} {P Q : Finset ℕ} {D : Data (n+1)}
  {G : List ℕ → Finset ℕ} {t : ℕ → ℕ} {l k : ℤ}
  {i : Fin (n+1)} {v : Bits (Side (n+1))}
  {C : Cut (n+1) h} {y : Part (n+1) h} {r : List ℕ} {g : Gate Q l k}

structure Evaluation (P Q : Finset ℕ) (G : List ℕ → Finset ℕ)
    (D : Data (n+1)) (t : ℕ → ℕ) (i : Fin (n+1)) (v : Bits (Side (n+1)))
    (C : Cut (n+1) h) (y : Part (n+1) h) (r : List ℕ)
    (l k : ℤ) (X Y C0 : ℝ) where
  gate : Gate Q l k
  s : Sources gate y
  sub : s.S ⊆ P
  cover : ∀ q ∈ Q, ∀ p ∈ P, uses Q G D i v C y r q p → p ∈ s.S
  eval : ∀ q ∈ Q, ∀ p ∈ s.S, uses Q G D i v C y r q p →
      gate.live p q ∧
      Sources.leftSign (D (ins C y r q) p) i v = s.W p q * s.a q ∧
      Sources.rightSign (D (ins C y r q) p) i v = s.Y p (q*s.borrowed) * s.b (q*s.borrowed)
  det : ∀ q ∈ Q, ∀ p ∈ s.S, ∀ p' ∈ s.S,
      s.lab p = s.lab p' → p%q = p'%q → s.col p q = s.col p' q →
      uses Q G D i v C y r q p → uses Q G D i v C y r q p' ∧ t p = t p' ∧
        agree i (D (ins C y r q) p) (D (ins C y r q) p')
  points : s.S.Nonempty →
    ∃ b : Rows s.trace gate (fun p q => s.W p q * s.Y p q) Y,
    ∀ e : Column y, Nonempty (WPoints b e X C0) ∨
      Nonempty (YPoints b e X C0) ∨ Nonempty (BothPoints s.W s.Y b e X)

lemma Evaluation.inputs (a : Evaluation P Q G D t i v C y r l k X Y C0)
    (S : Scale X h Q) (hh : 1 ≤ h) (hy : X ≤ Y) (L : Box.Law X h C0) :
    ∃ w : Trace y, Compatible P Q G D t i v C y r w ∧ Grid.IntegerInputs Q X Y w := by
  refine ⟨a.s.trace,a.s.compatible a.sub a.cover a.eval a.det,fun e => ?_⟩
  have hx := zero_le_one.trans S.large
  rcases a.s.S.eq_empty_or_nonempty with he|hn
  · exact no_rows (w:=a.s.trace) he e Q X Y hx (hx.trans hy)
  obtain ⟨b,H⟩ := a.points hn
  rcases H e with H|H|H <;> obtain ⟨u⟩ := H
  · exact (u.build S hh (hx.trans hy) hn).elim fun o => o.provides L S
  · exact (u.build S hh (hx.trans hy) hn).elim fun o => o.provides L S
  · exact (u.build S hh hy hn).elim fun o => o.provides S

def Evaluated (P Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ)
    (h : ℕ) (l k : ℤ) (X Y C0 : ℝ) : Prop :=
  ∀ i v, v ≠ 0 → ∃ C : Cut (n+1) h, ∀ y, ∀ r ∈ tuples n Q,
    Nonempty (Evaluation P Q G D t i v C y r l k X Y C0)

lemma Evaluated.lifts (H : Evaluated P Q G D t h l k X Y C0) (S : Scale X h Q)
    (hh : 1 ≤ h) (hy : X ≤ Y) (L : Box.Law X h C0) : Lifts P Q G D t h X Y := by
  intro i v hv
  obtain ⟨C,H⟩ := H i v hv
  exact ⟨C,fun y r hr => (H y r hr).elim fun a => a.inputs S hh hy L⟩

theorem from_rows {C0 : ℝ} (hc : 0 < C0) {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X →
      ∀ (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ) (x : ℕ → ℕ → Row),
      Matches P Q G D t x 0 l k → Evaluated P Q G D t h l k X (A*X) C0 →
      labeledGap P (twists (n+1) Q) 0 l k t x
        ((C/(log X)^r + charge P Q G D) * ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  obtain ⟨C,hC,H⟩ := from_integer_counts hb hk hu hA r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  have a := classes_allowed (M:=8 * ∏ b ∈ B, b) (dvd_mul_right _ _) B
  filter_upwards [H,scale_of_window a hk hu,Box.law hk hu hc,
    (height_tends hk).eventually (eventually_ge_atTop 1)] with X h s law hh
  intro m Q n hn P l k ha G D t x hm hl
  exact h n hn P l k ha G D t x hm (hl.lifts s hh (le_mul_of_one_le_left (zero_le_one.trans s.large) hA) law)

#print axioms from_rows
end FourSelmer.Chart
