import RMDiscard
import Block30
/-! Use the checked weighted Bombieri--Vinogradov theorem at the
actual affine sample. The bound is uniform in the marking and even
in the system of places. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
  FourSelmer.Pick
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag

lemma raise_log {X C r : ℝ} (hX : exp 1 ≤ X) (hC : 0 ≤ C) :
    C / (log X)^⌈r⌉₊ ≤ C / (log X)^r := by
  have hL := log_le_log (exp_pos 1) hX
  rw [log_exp] at hL
  have hp : 0 < log X := zero_lt_one.trans_le hL
  apply div_le_div_of_nonneg_left hC (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil r)

theorem charge_bound {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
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
      ∀ (V : Places) (ν : Bool) (f : Marks V ν l k (n+1) h P Q),
      (∀ m p e, MixedRule ν l k p m (f m p e).frame) →
      charge P Q (good P l k h) (matrix f) ≤ C/(log X)^r := by
  have bv : WeightedBV :=
    BombieriVinogradov.WeightedBombieriVinogradov.weighted_bombieri_vinogradov
  obtain ⟨C,hC,H⟩ := affine_clique bv hb hk hu hA ⌈r⌉₊
  refine ⟨2*C+rankBudget κ A r,add_pos (by positivity) (rankBudget_pos hk hA r),?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA,eventually_gt_atTop A,eventually_ge_atTop (exp 1),
    (height_tends hk).eventually (eventually_ge_atTop 65536),
    (height_tends hk).eventually (eventually_ge_atTop (8 * ∏ b ∈ B, b)),
    (height_tends hk).eventually (Signs.large_factor 34)] with X Hx z ha hx hh hM hbig
  intro h Q n hn P l k a u low low' V ν f L
  have d := scope z a u low (Q:=Q) rfl
  have old := Place.supported_old hb u hM (Q:=Q) rfl
  have big : ∀ q ∈ Q, 34 ≤ q := by
    intro q hq
    have hq' := ((mem_primePool _ _ _ _).mp hq).2.1
    exact Nat.cast_le.mp (hbig.trans hq'.le)
  have hp : 0 < P.card := by
    by_contra! he
    have hm := a.size
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at hm
    exact ((exp_pos _).trans_le hx).not_ge hm
  have hr := (Hx.2.2 P l k a).trans (raise_log (r:=r) hx hC.le)
  rw [add_div,mul_div_assoc]
  exact two_costs _ hn d.pool.basic hp Hx.2.1 hr
    (fun m hm => saving hk hx ha hh z a d old big low' hm hn f (L m) r)

#print axioms charge_bound
end FourSelmer.Diag
