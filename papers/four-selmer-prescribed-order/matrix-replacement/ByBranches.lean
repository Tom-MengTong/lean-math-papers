import RowFacts
import PerRow

/-! Replacement from finite arithmetic formulas at the moving prime.
There is no input giving short solutions, an aggregate budget, or a
cancellation estimate on the rows. Take both=False for single sources.
The joint branch uses the separate estimate on integral quadrics. -/
open FourSelmer.NormGrid
open Finset Real Filter FourSelmer.Replace FourSelmer.Sample
noncomputable section
namespace FourSelmer.Chart
variable {n h : ℕ} {X Y C0 : ℝ} {P Q : Finset ℕ} {D : Data (n+1)}
  {G : List ℕ → Finset ℕ} {t : ℕ → ℕ} {l k : ℤ}
  {i : Fin (n+1)} {v : Bits (Side (n+1))}
  {C : Cut (n+1) h} {y : Part (n+1) h} {r : List ℕ} {g : Gate Q l k}


variable {j : ℕ} {F : ℝ} {both : Prop}

structure LeftFormula (g : Gate Q l k) (S : Finset ℕ) (h : ℕ) extends Branch g S id h where
  large : ∀ p ∈ S, 2*A ≤ p^2
  avoid : ∀ p ∈ S, A.Coprime (affineValue l k p)

def Computed (both : Prop) (s : Sources g y) : Prop :=
  (∃ a : LeftFormula g s.S h, a.toBranch.realizes (fun p q => s.W p q * s.Y p q)) ∨
  (∃ a : Branch g s.S (affineValue l k) h, a.realizes (fun p q => s.W p q * s.Y p q)) ∨
  (both ∧ ∃ a : LeftFormula g s.S h, ∃ a' : Branch g s.S (affineValue l k) h,
    a.toBranch.realizes s.W ∧ a'.realizes s.Y)

structure ChartFormula (both : Prop) (P Q : Finset ℕ) (G : List ℕ → Finset ℕ)
    (D : Data (n+1)) (t : ℕ → ℕ) (i : Fin (n+1)) (v : Bits (Side (n+1)))
    (C : Cut (n+1) h) (y : Part (n+1) h) (r : List ℕ)
    (l k : ℤ) where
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
  support : s.S.Nonempty → Nonempty (Listed s) ∧ Computed both s

def Branched (both : Prop) (P Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1))
    (t : ℕ → ℕ) (h : ℕ) (l k : ℤ) : Prop :=
  ∀ i v, v ≠ 0 → ∃ C : Cut (n+1) h, ∀ y, ∀ r ∈ tuples n Q,
    Nonempty (ChartFormula both P Q G D t i v C y r l k)

theorem Branched.toEvaluated {B : Finset ℕ} (H : Branched both P Q G D t h l k)
    (z : NormGrid.Range X F h j) (ha : AffineSample B P l k F X)
    (hb : ∀ b ∈ B, b.Prime ∧ Odd b) (u : Supported B l k F X)
    [NeZero (8 * ∏ b ∈ B, b)]
    (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h)
    (surf : both → Quad.Estimate F) : Evaluated P Q G D t h l k X (F*X) F := by
  intro i v hv
  obtain ⟨C,H⟩ := H i v hv
  refine ⟨C,?_⟩
  intro y r hr
  obtain ⟨a⟩ := H y r hr
  refine ⟨⟨a.gate,a.s,a.sub,a.cover,a.eval,a.det,?_⟩⟩
  intro hne
  obtain ⟨⟨d⟩,c⟩ := a.support hne
  let b := d.rows z ha a.sub
  have U := d.arithmetic z ha a.sub hb u e
  let L : LeftFormula a.gate a.s.S h → LeftRows b := fun w => ⟨w.toBranch,w.large,w.avoid⟩
  refine ⟨b,fun col => ?_⟩
  rcases c with ⟨w,hw⟩|⟨w,hw⟩|⟨yes,w,w',hw,hw'⟩
  · exact Or.inl (U.singleW z (L w) hw col)
  · exact Or.inr (Or.inl (U.singleY z w hw col))
  · exact Or.inr (Or.inr (U.dual (T:=a.s.W) (V:=a.s.Y) z (surf yes) (L w) w' hw hw' col))

theorem from_branches {both : Prop} {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) (surf : both → Quad.Estimate A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X →
      ∀ (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ) (x : ℕ → ℕ → Row),
      Matches P Q G D t x 0 l k → Branched both P Q G D t h l k →
      labeledGap P (twists (n+1) Q) 0 l k t x
        ((C/(log X)^r + charge P Q G D) * ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  obtain ⟨C,hC,H⟩ := from_rows (zero_lt_one.trans_le hA) hb hk hu hA r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA] with X h z
  intro m Q n hn P l k ha u G D t x hm hl
  exact h n hn P l k ha G D t x hm (hl.toEvaluated z ha hb u rfl surf)

#print axioms from_branches
end FourSelmer.Chart
