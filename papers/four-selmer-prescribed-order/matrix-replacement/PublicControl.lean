import ByEntries

/-! Integer representatives bound all characters on the exposed trace. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
noncomputable section
open scoped Classical
namespace FourSelmer.Chart.Observe
open Real Filter FourSelmer.Sample
variable {n h : ℕ} {X Y C0 : ℝ} {P Q : Finset ℕ} {D : Data (n+1)}
  {G : List ℕ → Finset ℕ} {t : ℕ → ℕ} {l k : ℤ}
  {i : Fin (n+1)} {v : Bits (Side (n+1))}
  {C : Cut (n+1) h} {y : Part (n+1) h} {r : List ℕ} {j : ℕ} {F : ℝ} {both : Prop}

lemma inputs (a : Evaluation P Q G D t i v C y r l k X Y C0)
    (S : Scale X h Q) (hh : 1 ≤ h) (hy : X ≤ Y) (L : Box.Law X h C0) :
    Grid.IntegerInputs Q X Y a.s.trace := by
  intro e
  have hx := zero_le_one.trans S.large
  rcases a.s.S.eq_empty_or_nonempty with he|hn
  · exact no_rows (w:=a.s.trace) he e Q X Y hx (hx.trans hy)
  obtain ⟨b,H⟩ := a.points hn
  rcases H e with H|H|H <;> obtain ⟨u⟩ := H
  · exact (u.build S hh (hx.trans hy) hn).elim fun o => o.provides L S
  · exact (u.build S hh (hx.trans hy) hn).elim fun o => o.provides L S
  · exact (u.build S hh hy hn).elim fun o => o.provides S

theorem controls {B : Finset ℕ} (a : ChartFormula both P Q G D t i v C y r l k)
    (z : NormGrid.Range X F h j) (ha : AffineSample B P l k F X)
    (hb : ∀ b ∈ B, b.Prime ∧ Odd b) (u : Supported B l k F X)
    [NeZero (8 * ∏ b ∈ B, b)]
    (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h)
    (surf : both → Quad.Estimate F)
    (S : Scale X h Q) (hh : 1 ≤ h) (hy : X ≤ F*X) (L : Box.Law X h F) :
    Extends Q h X (F*X) a.s.trace := by
  refine Grid.extends_of_integer ?_ (a.s.compatible a.sub a.cover a.eval a.det).moving_le
  refine inputs (G:=G) (D:=D) (t:=t) (i:=i) (v:=v) (P:=P) (C:=C) (r:=r) (l:=l) (k:=k)
    ⟨a.gate,a.s,a.sub,a.cover,a.eval,a.det,?_⟩ S hh hy L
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


#print axioms controls
end FourSelmer.Chart.Observe
