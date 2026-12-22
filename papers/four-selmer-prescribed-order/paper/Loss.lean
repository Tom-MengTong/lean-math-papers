import Products
import Window
import Savings

/-! Sum over all possible small factors before conditioning on the rows.
The upper bound is for products gu themselves, hence applies to any injectively
parametrised subfamily. -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

variable {Q : Finset ℕ} {Y h M D : ℕ}

def factors (M Y : ℕ) : Finset ℕ :=
  (Icc 2 Y).filter fun g => g*g ≤ Y ∧ Squarefree g ∧ g % 2 = 1 ∧ M.Coprime g

theorem mem_factors {g : ℕ} :
    g ∈ factors M Y ↔ 1 < g ∧ g*g ≤ Y ∧ Squarefree g ∧ Odd g ∧ M.Coprime g := by
  rw [factors,mem_filter,mem_Icc,Nat.odd_iff]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨h,h',hh⟩
    exact ⟨⟨h,(Nat.le_mul_of_pos_right g (by omega)).trans h'⟩,h',hh⟩

def rare (Q : Finset ℕ) (M Y : ℕ) :=
  (factors M Y).filter fun g => 4 * (negative Q g).card < Q.card

def productLoss (Q : Finset ℕ) (h M Y : ℕ) :=
  ∑ l ∈ tuples (2*h) Q, ((badProducts Q Y (factors M Y) l).card:ℝ)

theorem weighted_trivial (i : ℕ) (Q S : Finset ℕ) : weightedCount i Q S ≤ count i Q := by
  calc
    _ ≤ ∑ _ ∈ tuples i Q, (1:ℝ) :=
      sum_le_sum fun _ _ => pow_le_one₀ (by norm_num) (by norm_num)
    _ = _ := by simp [count]

private theorem weighted_split (H : Statistics h Q) (M Y : ℕ) :
    ∑ g ∈ factors M Y, (g:ℝ)⁻¹ * weightedCount (2*h) Q (negative Q g) ≤
    ((∑ g ∈ rare Q M Y, (g:ℝ)⁻¹) +
      (∑ g ∈ factors M Y, (g:ℝ)⁻¹) * penalty h Q.card) * count (2*h) Q := by
  have hp := penalty_nonneg h Q.card
  have hc := (H.tuples _ le_rfl).1.le
  rw [add_mul, sum_mul, sum_mul, sum_mul]
  rw [← sum_filter_add_sum_filter_not (factors M Y)
    (fun g => 4 * (negative Q g).card < Q.card)]
  refine add_le_add (sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (weighted_trivial _ _ _) (by positivity)) ?_
  refine le_trans (sum_le_sum fun g hg => ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun g _ _ => mul_nonneg (mul_nonneg (by positivity) hp) hc)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (H.weighted _ le_rfl g (le_of_not_gt (mem_filter.mp hg).2)) (by positivity)

theorem loss_finite (H : Statistics h Q) (M : ℕ)
    (hlo : ((cutoff h)^(2*h))^2 ≤ (Y:ℝ)) (hhi : Y ≤ 2^(D*h^2)) :
    productLoss Q h M Y ≤ 3*Y*
      (((∑ g ∈ rare Q M Y, (g:ℝ)⁻¹) +
      (D:ℝ)*h^2 * penalty h Q.card) * count (2*h) Q) := by
  have hrec : ∑ g ∈ factors M Y, (g:ℝ)⁻¹ ≤ (D:ℝ)*h^2 := by
    have h := reciprocal_cost (factors M Y) (j:=D*h^2) (fun g he =>
      ⟨(mem_factors.mp he).1,(mem_Icc.mp (mem_filter.mp he).1).2.trans hhi⟩)
    push_cast at h
    exact h
  refine (products_sum H.pool hlo (factors M Y) (fun g he =>
    ⟨lt_trans Nat.zero_lt_one (mem_factors.mp he).1,(mem_factors.mp he).2.1⟩)).trans ?_
  refine mul_le_mul_of_nonneg_left ((weighted_split H M Y).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right hrec (penalty_nonneg _ _)) _)
    (H.tuples _ le_rfl).1.le


/-- For every fixed D we allow *every* natural row cutoff Y in the
admissible range at each h. The implied constant is independent of Y. -/
theorem loss_negligible (weighted : WeightedBV) [NeZero M]
    {A : Finset (ZMod M)} (ha : Allowed A) (hne : A.Nonempty) (D r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ Y : ℕ,
      ((cutoff h)^(2*h))^2 ≤ (Y:ℝ) → Y ≤ 2^(D*h^2) →
      productLoss (window A h) h M Y * (h:ℝ)^r ≤
        C * Y * count (2*h) (window A h) := by
  obtain ⟨c,hc,H⟩ := window_exceptions weighted ha hne D r
  have hp : 0 ≤ penaltyCost (r+2) := by unfold penaltyCost; positivity
  refine ⟨3*(c+D*penaltyCost (r+2)),by positivity,?_⟩
  filter_upwards [H,window_statistics ha hne] with h H₁ H₂
  intro Y hlo hhi
  let Q := window A h
  have hex : (∑ g ∈ rare Q M Y, (g:ℝ)⁻¹) * (h:ℝ)^r ≤ c := by
    apply H₁
    intro g hgr
    obtain ⟨hg,hg'⟩ := mem_filter.mp hgr
    obtain ⟨h1,_,hs,ho,hm⟩ := mem_factors.mp hg
    exact ⟨h1,(mem_Icc.mp (mem_filter.mp hg).1).2.trans hhi,hs,ho,hm,hg'⟩
  have hpe := mul_le_mul_of_nonneg_left (penalty_saving H₂.large (r+2)) (Nat.cast_nonneg (α:=ℝ) D)
  have hs : ((∑ g ∈ rare Q M Y, (g:ℝ)⁻¹) + (D:ℝ)*h^2*penalty h Q.card) *
      (h:ℝ)^r ≤ c+D*penaltyCost (r+2) := by
    rw [add_mul]
    refine add_le_add hex (le_trans (le_of_eq ?_) hpe)
    change _ = (D:ℝ) * (penalty h Q.card * (h:ℝ)^(r+2))
    ring
  refine (mul_le_mul_of_nonneg_right (loss_finite H₂ M hlo hhi)
    (pow_nonneg (Nat.cast_nonneg h) r)).trans ?_
  have hh := mul_le_mul_of_nonneg_right hs (mul_nonneg
    (show (0:ℝ) ≤ 3*Y by positivity) (H₂.tuples (2*h) le_rfl).1.le)
  unfold Q at hh
  exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))

#print axioms loss_negligible
#print axioms loss_finite
end
end FourSelmer
