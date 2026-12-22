import NEReal
import NEGap
import OZReport

/-! One natural height threshold works for all sparse populations, including
both sets of good fibres. The smaller height below refers only to the failure
of the permitted window. -/
open Filter Real FourSelmer.Natural FourSelmer.Gaussian FourSelmer.Fibers
open FourSelmer.Sample FourSelmer.Together
noncomputable section
namespace FourSelmer.Smith

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {c R ε X d : ℝ} {h m : ℕ}
  {J : Type} {S : Finset J} {x : J → Row} {t : J → ℕ}

structure Bounds (W : WeierstrassCurve ℚ) [W.IsElliptic] (c R ε Y : ℝ)
    (h m : ℕ) (sf : Bool) (S : Finset J) (x : J → Row) : Prop where
  window : allowed c Y m
  law : Order W c Y sf m
  nonneg : 0 ≤ 1 - V W sf Y m (mass S) (fun i => x i.val)
  rate : 1 - V W sf Y m (mass S) (fun i => x i.val) ≤ gap W c Y R h m
  close : 1 - V W sf Y m (mass S) (fun i => x i.val) < ε

structure Joint (W : WeierstrassCurve ℚ) [W.IsElliptic] (c R ε d X L : ℝ)
    (h : ℕ) (S : Finset J) (x : J → Row) (t : J → ℕ) : Prop where
  sparse : Report R d X h S x t
  uniform : ∀ m, centralOrder R h m → ∀ Y, L ≤ Y → allowed c Y m →
    ∀ sf, Bounds W c R ε Y h m sf S x
  above : ∀ m, centralOrder R h m → ∀ Y, L ≤ Y → (h:ℝ)^5 ≤ triple Y →
    ∀ sf, Bounds W c R ε Y h m sf S x
  explicitHeight : ∀ m, centralOrder R h m → ∀ sf, Bounds W c R ε (high h) h m sf S x
  outside : ∀ m, centralOrder R h m → ¬allowed c (low h) m

def Extend (W : WeierstrassCurve ℚ) [W.IsElliptic] (c R ε L : ℝ) (h : ℕ) : Prop :=
  ∀ {J : Type} {S : Finset J} {x : J → Row} {t : J → ℕ} {d X : ℝ},
    Report R d X h S x t → Joint W c R ε d X L h S x t

theorem Conclusion.extend (e : Conclusion W c) (a : 0 ≤ R) (b : 0 < ε) :
    ∃ L : ℝ, ∀ᶠ h : ℕ in atTop, Extend W c R ε L h := by
  obtain ⟨L,step⟩ := e.separated a b
  obtain ⟨Z,direct⟩ := eventually_atTop.1 e.all
  refine ⟨max (L:ℝ) Z,?_⟩
  filter_upwards [eventually_ge_atTop L,interior a,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 20),
    cover e.pos a,miss e.pos a,
    high_tends.eventually (eventually_ge_atTop (max (L:ℝ) Z))] with h t i j w u k
  intro J S x g d X p
  have nn : ∀ i, 0 ≤ mass S i := by intro i;unfold mass;positivity
  have f : ∀ m, centralOrder R h m → ∀ Y, max (L:ℝ) Z ≤ Y → allowed c Y m →
      ∀ sf, Bounds W c R ε Y h m sf S x := by
    intro m hm Y v r sf
    have n : (10:ℝ) ≤ m := by linarith only [middle i hm |>.1, show (20:ℝ) ≤ h from j]
    have y := (direct Y (le_trans (le_max_right _ _) v) sf).2 _ r
    have z := y.comparison (by exact_mod_cast n) nn (p.orders m hm)
    exact ⟨r,y,z.1,z.2,(step Y h (le_trans (le_max_left _ _) v) t sf m r hm nn (p.orders m hm)).2⟩
  exact ⟨p,f,fun m u Y v r => f m u Y v (w Y r m u),
    fun m v => f m v _ k (w _ (high_exact h).ge m v),u⟩

#print axioms Conclusion.extend
end FourSelmer.Smith
