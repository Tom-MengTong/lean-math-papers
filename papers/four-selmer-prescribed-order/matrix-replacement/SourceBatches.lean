import QuadWords
import ArithmeticPlan

/-! Specialize the analytic lifts to actual finite boxes and norm
surfaces. The bounds here are on *sizes*, before any averaging over
moving primes and without any unproved sign-cancellation assumption. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
variable {n h : ℕ} {X Y C : ℝ} {Q : Finset ℕ} {y : Part (n+1) h}
  {w : Trace y} {e : Column y}

structure Batches (w : Trace y) (I : Type) where
  Γ : Type
  [fin : Fintype Γ]
  row : ℕ → Γ
  point : ℕ → I
  z : Γ → ℕ
  lab : Γ → w.Θ
  χ : Γ → ℕ → I → ℂ
  addr : Γ → ℕ → I → ℕ

attribute [instance] Batches.fin

namespace Batches
variable {I : Type}
structure Placement (b : Batches w I) (e : Column y) (Q : Finset ℕ) (Y : ℝ) : Prop where
  size : (w.S.card:ℝ) ≤ Y
  zmax : ∀ p ∈ w.S, 0 < b.z (b.row p) ∧ (b.z (b.row p):ℝ) ≤ exp (161*(h:ℝ)^2)
  unique : ∀ p ∈ w.S, ∀ p' ∈ w.S, b.row p = b.row p' → b.point p = b.point p' → p = p'
  same : ∀ p ∈ w.S, b.lab (b.row p) = w.lab p
  omit_zero : ∀ p ∈ w.S, ∀ q ∈ Q, q ∣ b.z (b.row p) → b.χ (b.row p) q (b.point p) = 0
  addr_eq : ∀ p ∈ w.S, ∀ q ∈ Q, ¬ q ∣ b.z (b.row p) →
    b.addr (b.row p) q (b.point p) = p%q
  phase_eq : ∀ p ∈ w.S, ∀ q ∈ Q, ¬ q ∣ b.z (b.row p) →
    b.χ (b.row p) q (b.point p) = twistSign w e p q

def grid (b : Batches w I) (T : b.Γ → Finset I) (wt : b.Γ → I → ℝ)
    (err : b.Γ → ℝ) (k : ℕ) (a σ : ℝ) : Grid w :=
  ⟨I,b.Γ,T,wt,b.row,b.point,b.z,b.lab,b.χ,b.addr,err,k,a,σ⟩

end Batches

def Provided (w : Trace y) (Q : Finset ℕ) (X Y : ℝ) (e : Column y) : Prop :=
  ∃ g : Grid w, g.Fits Q X Y e ∧ g.IntegerCounts Q

structure One (w : Trace y) (e : Column y) (Q : Finset ℕ) (X Y C : ℝ) where
  b : Batches w (ℕ × ℕ)
  loc : b.Placement e Q Y
  D : b.Γ → Box
  selected : ∀ p ∈ w.S, b.point p ∈ (D (b.row p)).T
  valid : ∀ r, (D r).Valid X h C
  sym : ∀ r, (D r).Symbols Q (b.χ r) (b.addr r)
  volume : (∑ r, (D r).area) * (2 * exp (√(h:ℝ))) ≤ Y * exp (425*(h:ℝ)^2)

theorem One.provides (t : One w e Q X Y C) (L : Box.Law X h C) (S : Scale X h Q) :
    Provided w Q X Y e := by
  let g := t.b.grid (fun r => (t.D r).T) (fun _ _ => 1)
    (fun r => (t.D r).area * X^(-(1/5):ℝ)) (10*h) 425 (1/5)
  have hx := zero_le_one.trans S.large
  have ha (r : t.b.Γ) : 0 ≤ (t.D r).area := by unfold Box.area; positivity
  refine ⟨g,⟨t.loc.size,t.loc.zmax,fun _ _ _ => zero_le_one,fun r =>
    mul_nonneg (ha r) (rpow_nonneg hx _),t.selected,fun _ _ => le_rfl,
    t.loc.unique,t.loc.same,?_,t.loc.omit_zero,t.loc.addr_eq,t.loc.phase_eq,
    Or.inl ⟨rfl,le_rfl⟩,by change (19:ℝ)/100 ≤ 1/5; norm_num,?_,?_⟩,?_⟩
  · exact fun r _ hq _ hx => (t.sym r).small hq hx
  · exact (sum_le_sum fun r _ => (L (t.D r) (t.valid r)).1).trans
      (by have hv := t.volume; rw [sum_mul] at hv; exact hv)
  · have hu : 1 ≤ 2 * exp (√(h:ℝ)) := by
      linarith [one_le_exp_iff.mpr (sqrt_nonneg (h:ℝ))]
    have hv := (le_mul_of_one_le_right (sum_nonneg fun r _ => ha r) hu).trans t.volume
    exact (sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hv (rpow_nonneg hx _))
  · exact fun r B hB s hs => Box.words L (t.valid r) S (t.sym r) rfl B hB s hs

structure Two (w : Trace y) (e : Column y) (Q : Finset ℕ) (X Y : ℝ) where
  b : Batches w Pt
  loc : b.Placement e Q Y
  F : b.Γ → Quad
  wt : b.Γ → Pt → ℝ
  K : ℝ
  pos : 0 ≤ K
  selected : ∀ p ∈ w.S, b.point p ∈ (F (b.row p)).T
  major : ∀ p ∈ w.S, 1 ≤ wt (b.row p) (b.point p)
  nonneg : ∀ r x, x ∈ (F r).T → 0 ≤ wt r x
  size : ∀ r, (F r).Size
  sym : ∀ r, (F r).Symbols Q (b.χ r) (b.addr r)
  common : ∀ r, (F r).Common (wt r) K
  volume : (∑ r, ((F r).main K + (F r).err K 1)) ≤ Y * exp (1700*(h:ℝ)^2)
  total : (∑ r, (F r).target K X) ≤ Y * exp (1700*(h:ℝ)^2) * X^(-(19/100):ℝ)

theorem Two.provides (t : Two w e Q X Y) (S : Scale X h Q) :
    Provided w Q X Y e := by
  let g := t.b.grid (fun r => (t.F r).T) t.wt
    (fun r => (t.F r).target t.K X) (40*h) 1700 (19/100)
  have hx := zero_le_one.trans S.large
  refine ⟨g,⟨t.loc.size,t.loc.zmax,t.nonneg,?_,t.selected,t.major,
    t.loc.unique,t.loc.same,?_,t.loc.omit_zero,t.loc.addr_eq,t.loc.phase_eq,
    Or.inr ⟨rfl,le_rfl⟩,le_rfl,?_,t.total⟩,?_⟩
  · intro r
    have hk := t.pos
    change 0 ≤ (t.F r).target t.K X
    unfold Quad.target; positivity
  · exact fun r _ hq _ hx => (t.sym r).small hq hx
  · exact (sum_le_sum fun r _ => (t.common r).mass).trans t.volume
  · exact fun r B hB s hs => Quad.words (t.common r) t.pos S (t.sym r) rfl B hB s hs

#print axioms One.provides
#print axioms Two.provides
end
end FourSelmer.NormGrid
