import PrimeGaps07998.PrefixSpan

/-! Linear extension of an estimate on the three tagged types.
The unit × unit term is removed once; unit indices inside other
prefixes are retained. Both cross orientations are charged. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset

def form (N : ℕ) (F : ℕ → ℝ) (f g : Column) : ℝ :=
  ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, f d * g e * F (d*e)

theorem form_comm (N : ℕ) (F : ℕ → ℝ) (f g : Column) :
    form N F f g = form N F g f := by
  rw [form,form,sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by rw [mul_comm (f e),mul_comm e d]

def linear (N : ℕ) (F : ℕ → ℝ) (g : Column) : Column →ₗ[ℝ] ℝ where
  toFun f := form N F f g
  map_add' f h := by simp only [form,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' z f := by simp only [form,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum]

theorem form_add (N : ℕ) (F : ℕ → ℝ) (f g h : Column) :
    form N F (f+g) h = form N F f h + form N F g h :=
  map_add (linear N F h) f g

theorem form_one {N : ℕ} (hn : 1 ≤ N) (F : ℕ → ℝ) :
    form N F unitCol unitCol = F 1 := by
  have h : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl,hn⟩
  simp [form,unitCol,ite_mul,Finset.sum_ite_eq',h]

def remove (N : ℕ) (f : Column) (F : ℕ → ℝ) := form N F f f - F 1

theorem remove_expand {N : ℕ} (hn : 1 ≤ N) (f : Column) (F : ℕ → ℝ) :
    remove N f F =
      2 * form N F (f-unitCol) unitCol + form N F (f-unitCol) (f-unitCol) := by
  let r := f - unitCol
  have he : f = r + unitCol := (sub_add_cancel _ _).symm
  have hm : form N F f f = form N F (r+unitCol) (r+unitCol) := by
    exact congrArg₂ (form N F) he he
  rw [remove,hm,form_add,form_comm _ _ r,form_add,form_comm _ _ unitCol (r+unitCol),
    form_add,form_one hn,form_comm _ _ unitCol r]
  unfold r
  ring

def Loss (J : ℕ) := 2 * budget J + budget J * budget J

theorem loss_nn (J : ℕ) : 0 ≤ Loss J :=
  add_nonneg (mul_nonneg (by norm_num) (budget_nonneg J)) (mul_self_nonneg _)

theorem extend {J : ℕ} {L X : ℝ} (hl : 0 < L) (hj : 0 < J) (hx : 0 ≤ X)
    (F : ℕ → ℝ) (hb : ∀ f g : Column, Atom L f → (Atom L g ∨ g = unitCol) →
      |form (cutoff L β) F f g| ≤ X) :
    |remove (cutoff L β) (columnsAt L J).total F| ≤ Loss J * X := by
  let N := cutoff L β
  let r := rest L J
  have hs := rest_span hl hj
  have hu : |form N F r unitCol| ≤ budget J * X :=
    hs (linear N F unitCol) X hx fun f hf => hb f _ hf (Or.inr rfl)
  have hrr : |form N F r r| ≤ budget J * (budget J * X) := by
    refine hs (linear N F r) _ (mul_nonneg (budget_nonneg J) hx) (fun f hf => ?_)
    change |form N F f r| ≤ _
    rw [form_comm]
    exact hs (linear N F f) X hx fun g hg => hb g f hg (Or.inl hf)
  rw [remove_expand (cutoff_pos hl.le (by norm_num [β]))]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 2 * |form N F r unitCol| + |form N F r r| ≤ _
  unfold Loss
  linarith only [hu,hrr]

end PrimeGaps.Sharp
