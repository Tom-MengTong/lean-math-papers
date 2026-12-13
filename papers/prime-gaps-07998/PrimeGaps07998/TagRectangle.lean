import PrimeGaps07998.TestPair

/-! Uniform bilinear bound over the two supplementary coordinates, with the full Mangoldt response inside each entry. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open scoped ArithmeticFunction
open Truncated Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Sets ι} {f : Weights ι}
  {R S : Finset ℕ} {u v : ℕ → ℝ} {L c C t y z : ℝ} {T N : ℕ}

def price (L : ℝ) := 127 * tuplePrice L

structure Ready (L c C : ℝ) : Prop extends Ample L c C where
  logroom : 2*L ≤ HB.B L
  seven : SevenAt L

theorem ready (hc : Strips.Law c C) :
    ∀ᶠ L : ℝ in Filter.atTop, Ready L c C := by
  filter_upwards [ample hc,power_absorb 1 delta_pos zero_lt_one 2,Truncated.seven 2]
    with L h h' h₇
  exact ⟨h,by simpa [HB.B,p] using h',h₇⟩

def form (L t y z : ℝ) (r s : ℕ) := entry (cutoff L β) (top L t y) y z (r*s)

theorem Tags.actual (g : Tags L t R S) (h : Ready L c C)
    (be : Regime L y z (exp (t*L))) (hu : ∀ r ∈ R, |u r| ≤ HB.B L)
    (hv : ∀ s ∈ S, |v s| ≤ HB.B L) :
    |Masks.pair R S (form L t y z) u v| ≤ price L := by
  unfold price form
  rw [← view_mangoldt]
  apply accounts.mangoldt h.toAmple h.logroom h.seven be
  intro a ha
  obtain ⟨ι,fi,de,A,f,hd,hf,he⟩ := ha
  change |∑ k ∈ Icc 1 (top L t y), a k * view (cutoff L β) (top L t y) y z R S u v k| ≤ _
  rw [he _ view_inside,view_word]
  exact tuple_total h.toAmple (g.profile hd hf hu hv) (g.bounded hf) be

theorem Tags.bound (g : Tags L t R S) (h : Ready L c C)
    (be : Regime L y z (exp (t*L))) :
    Masks.Bound R S (form L t y z) (price L) := by
  intro u v hu hv
  exact g.actual h be (fun r _ => (hu r).trans h.one) (fun s _ => (hv s).trans h.one)

end PrimeGaps.HB
