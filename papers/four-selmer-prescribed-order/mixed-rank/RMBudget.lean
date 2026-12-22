import RMCRT
/-! Majorize, at once, all possible supports. The desired bit may
depend on the entire support and all the fixed data. -/
open Finset FourSelmer.Replace
namespace FourSelmer.Diag
noncomputable section
variable {S V : Finset ℕ} {E : ∀ a : ℕ, Entry a}

def Dense (S : Finset ℕ) (E : ∀ a : ℕ, Entry a) :=
  (∀ q ∈ S, q.Prime) ∧ ∀ q ∈ S, ∀ [NeZero q], Rich (E q)

abbrev Wants := Finset ℕ → ℕ → Bit

def factor (E : ∀ a : ℕ, Entry a) (T : Wants) (V : Finset ℕ) (q : ℕ) (x : ZMod q) :=
  if q ∈ V then takeW (E q) (T V q) x else skipW (E q) x

def weight (E : ∀ a : ℕ, Entry a) (T : Wants) (S V : Finset ℕ) (p : ℕ) :=
  ∏ q ∈ S, factor E T V q p

def allowance (E : ∀ a : ℕ, Entry a) (T : Wants) (S : Finset ℕ) (p : ℕ) :=
  ∑ V ∈ S.powerset, weight E T S V p

lemma weight_nn (E : ∀ a : ℕ, Entry a) (T : Wants) (S V : Finset ℕ) (p : ℕ) :
    0 ≤ weight E T S V p := by
  refine prod_nonneg fun q _ => ?_
  unfold factor
  split
  · exact take_nn _ _ _
  · exact skip_nn _ _

lemma allowance_nn (E : ∀ a : ℕ, Entry a) (T : Wants) (S : Finset ℕ) (p : ℕ) :
    0 ≤ allowance E T S p := sum_nonneg fun _ _ => weight_nn _ _ _ _ _

lemma allowance_period (E : ∀ a : ℕ, Entry a) (T : Wants) (S : Finset ℕ) (p : ℕ) :
    allowance E T S (p%modulus S) = allowance E T S p :=
  sum_congr rfl fun V _ => periodic (factor E T V) S p

lemma weight_bound (T : Wants) (he : Dense S E) (hv : V ⊆ S) :
    (∑ p ∈ range (modulus S), weight E T S V p) ≤
      (∏ q ∈ V, budget (E q)) * ∏ q ∈ S \ V, skipMass (E q) := by
  unfold weight
  rw [complete _ he.1]
  let g (q : ℕ) := if q ∈ V then budget (E q) else skipMass (E q)
  have hg : (∏ q ∈ S, g q) =
      (∏ q ∈ V, budget (E q)) * ∏ q ∈ S \ V, skipMass (E q) := by
    rw [←prod_sdiff hv,mul_comm]
    exact congrArg₂ (· * ·) (prod_congr rfl fun q h => ite_eq_left h)
      (prod_congr rfl fun q h => ite_eq_right (mem_sdiff.mp h).2)
  rw [←hg]
  refine prod_le_prod₀ (fun q _ => sum_nonneg fun i _ => ?_) ?_
  · unfold factor; split
    · exact take_nn _ _ _
    · exact skip_nn _ _
  · intro q hq
    let _ : NeZero q := ⟨(he.1 _ hq).ne_zero⟩
    by_cases h : q ∈ V
    · simpa only [factor,ite_eq_left h,g] using take_le (he.2 q hq) (T V q)
    · simp only [factor,ite_eq_right h,g,skipMass,le_refl]

theorem complete_allowance (T : Wants) (he : Dense S E) :
    (∑ p ∈ range (modulus S), allowance E T S p) ≤
      (31/32:ℝ)^S.card * modulus S := by
  unfold allowance
  rw [sum_comm]
  refine (sum_le_sum fun V h => weight_bound T he (mem_powerset.mp h)).trans_eq ?_
  rw [←prod_add (fun q => budget (E q)) (fun q => skipMass (E q))]
  simp only [budget,sub_add_cancel,prod_mul_distrib,prod_const,modulus,Nat.cast_prod]

#print axioms complete_allowance
end
end FourSelmer.Diag
