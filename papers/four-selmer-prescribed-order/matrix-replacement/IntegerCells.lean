import PartsToTagged

/-! Nonnegative enlargement and denominator omissions. Neither the ground
sets nor the maps from rows can depend on the row weights or on the test. -/
open Finset Real FourSelmer.Replace
noncomputable section
open scoped Classical
namespace FourSelmer.Chart
variable {n h : ℕ} {X Y : ℝ} {P Q : Finset ℕ} {y : Part (n+1) h} {w : Trace y}
  {e : Column y}

/-- The same integer coordinates supply all moving-prime tests. A
denominator zero is charged once, before any moment is expanded. -/
structure Grid (w : Trace y) where
  A : Type
  Γ : Type
  [fg : Fintype Γ]
  T : Γ → Finset A
  wt : Γ → A → ℝ
  row : ℕ → Γ
  point : ℕ → A
  z : Γ → ℕ
  lab : Γ → w.Θ
  χ : Γ → ℕ → A → ℂ
  addr : Γ → ℕ → A → ℕ
  err : Γ → ℝ
  k : ℕ
  a : ℝ
  σ : ℝ

attribute [instance] Grid.fg
namespace Grid
variable (g : Grid w)

def test (b : ℕ → w.Θ → ℕ → ℂ) (r : g.Γ) (q : ℕ) (x : g.A) :=
  b q (g.lab r) (g.addr r q x) * g.χ r q x

def allPoints : Finset (g.Γ × g.A) :=
  univ.biUnion fun γ => (g.T γ).image (Prod.mk γ)

@[simp] theorem mem_allPoints (v : g.Γ × g.A) :
    v ∈ g.allPoints ↔ v.2 ∈ g.T v.1 := by
  cases v; simp [allPoints]

def asCell (b : ℕ → w.Θ → ℕ → ℂ) (c : ℕ → ℂ) : Cell where
  P := ℕ
  X := g.Γ × g.A
  S := w.S
  T := g.allPoints
  ξ p := (g.row p,g.point p)
  c := c
  w x := g.wt x.1 x.2
  ψ q x := g.test b x.1 q x.2
  z p := g.z (g.row p)
  labels := Fintype.card g.Γ
  g x := Fintype.equivFin g.Γ x.1
  d j := g.err ((Fintype.equivFin g.Γ).symm j)

theorem sum_points (f : g.Γ → g.A → ℝ) :
    ∑ x ∈ g.allPoints, f x.1 x.2 = ∑ γ, ∑ x ∈ g.T γ, f γ x := by
  rw [allPoints,sum_biUnion]
  · exact sum_congr rfl fun γ _ => sum_image (f:=fun x => f x.1 x.2)
      (show Function.Injective (Prod.mk γ : g.A → g.Γ × g.A) from fun _ _ h =>
        congrArg Prod.snd h).injOn
  · intro i _ j _ hij
    simp only [Function.onFun,disjoint_left]
    rintro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,e⟩ := mem_image.mp hy
    exact hij (congrArg Prod.fst e.symm)

structure Fits (Q : Finset ℕ) (X Y : ℝ) (e : Column y) : Prop where
  size : (w.S.card:ℝ) ≤ Y
  zmax : ∀ p ∈ w.S, 0 < g.z (g.row p) ∧ (g.z (g.row p):ℝ) ≤ exp (161*(h:ℝ)^2)
  nonneg : ∀ r x, x ∈ g.T r → 0 ≤ g.wt r x
  errpos : ∀ r, 0 ≤ g.err r
  selected : ∀ p ∈ w.S, g.point p ∈ g.T (g.row p)
  major : ∀ p ∈ w.S, 1 ≤ g.wt (g.row p) (g.point p)
  unique : ∀ p ∈ w.S, ∀ p' ∈ w.S, g.row p = g.row p' → g.point p = g.point p' → p = p'
  same : ∀ p ∈ w.S, g.lab (g.row p) = w.lab p
  small : ∀ r, ∀ q ∈ Q, ∀ x ∈ g.T r, ‖g.χ r q x‖ ≤ 1
  omit_zero : ∀ p ∈ w.S, ∀ q ∈ Q, q ∣ g.z (g.row p) → g.χ (g.row p) q (g.point p) = 0
  addr_eq : ∀ p ∈ w.S, ∀ q ∈ Q, ¬ q ∣ g.z (g.row p) →
    g.addr (g.row p) q (g.point p) = p%q
  phase_eq : ∀ p ∈ w.S, ∀ q ∈ Q, ¬ q ∣ g.z (g.row p) →
    g.χ (g.row p) q (g.point p) = twistSign w e p q
  scale : rangeOK h g.k g.a
  saving : 19/100 ≤ g.σ
  mass : (∑ r, ∑ x ∈ g.T r, g.wt r x) ≤ Y * exp (g.a*(h:ℝ)^2)
  total : (∑ r, g.err r) ≤ Y * exp (g.a*(h:ℝ)^2) * X^(-g.σ)

variable {g} {c : ℕ → ℂ} {b : ℕ → w.Θ → ℕ → ℂ}

theorem Fits.bound (f : g.Fits Q X Y e) (hb : ∀ q θ z, ‖b q θ z‖ ≤ 1)
    (hc : ∀ p ∈ w.S, ‖c p‖ ≤ 1) (hw : ∀ p ∈ w.S, ∀ q ∈ Q, ‖w.moving p q‖ ≤ 1)
    {q : ℕ} (hq : q ∈ Q) :
    ‖∑ p ∈ w.S, c p * (b q (w.lab p) (p%q) * twistSign w e p q)‖ ≤ (g.asCell b c).cost q := by
  let F p := c p * (b q (w.lab p) (p%q) * twistSign w e p q)
  let V p := c p * g.test b (g.row p) q (g.point p)
  refine (norm_le_norm_sub_add (∑ p ∈ w.S, F p) (∑ p ∈ w.S, V p)).trans ?_
  rw [add_comm,←sum_sub_distrib]
  refine add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_))
  change ‖F p - V p‖ ≤ if q ∣ g.z (g.row p) then (1:ℝ) else 0
  unfold F V test
  rw [f.same p hp]
  split
  · next he =>
    rw [f.omit_zero p hp q hq he,mul_zero,mul_zero,sub_zero,twistSign,norm_mul,norm_mul,
      norm_mul,norm_walsh,one_mul]
    exact (mul_le_of_le_one_left (by positivity) (hc _ hp)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hb _ _ _)).trans (hw _ hp _ hq))
  · next he =>
    rw [f.addr_eq p hp q hq he, f.phase_eq p hp q hq he,sub_self,norm_zero]

#print axioms sum_points
#print axioms Fits.bound
end Grid
end FourSelmer.Chart
