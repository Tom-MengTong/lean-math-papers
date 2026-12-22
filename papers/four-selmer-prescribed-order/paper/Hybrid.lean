import BitFourier
import Mathlib.Algebra.BigOperators.Fin

/-! Exact hybrid expansion for an arbitrary bounded test on all blocks.
First average over previously replaced groups, then apply Walsh inversion
to the single group being replaced. No independence of arithmetic entries. -/

open Finset
namespace FourSelmer.Replace
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

theorem mean_const [Nonempty α] (c : ℂ) : mean (fun _ : α => c) = c := by
  have hc : (Fintype.card α:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=α)).ne'
  rw [mean,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hc]

theorem mean_swap (f : α → β → ℂ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean,← Finset.sum_div]
  rw [sum_comm,div_right_comm]

theorem mean_translate [AddGroup α] (f : α → ℂ) (a : α) :
    mean (fun x => f (x+a)) = mean f := by
  unfold mean
  exact congrArg (fun c : ℂ => c / (Fintype.card α : ℂ)) (Equiv.sum_comp (Equiv.addRight a) f)

theorem telescoping (n : ℕ) (F : ℕ → ℂ) :
    ∑ i : Fin n, (F i.val - F (i.val+1)) = F 0 - F n := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ]
    rw [ih (fun i => F (i+1))]
    ring

variable {ι : Type} {n : ℕ}

abbrev ArrayBits (n : ℕ) (ι : Type) := Fin n → Bits ι

def spliceAt (k : ℕ) (x z : ArrayBits n ι) : ArrayBits n ι :=
  fun j => if j.val < k then z j else x j

def slot (i : Fin n) (x z : ArrayBits n ι) (v : Bits ι) : ArrayBits n ι :=
  fun j => if j < i then z j else if j = i then v else x j

/-- The current slot is saved for Fourier expansion. Only strictly later
unreplaced groups are read from x. -/
theorem slot_congr (i : Fin n) (x y z : ArrayBits n ι) (v : Bits ι)
    (h : ∀ j, i < j → x j = y j) : slot i x z v = slot i y z v := by
  funext j
  by_cases hj : j < i
  · simp [slot,hj]
  by_cases he : j=i
  · simp [slot,he]
  simp [slot,hj,he,h j (lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm he))]

variable [Fintype ι] [DecidableEq ι]

def stage (φ : ArrayBits n ι → ℂ) (x : ArrayBits n ι) (k : ℕ) :=
  mean fun z => φ (spliceAt k x z)

def step (φ : ArrayBits n ι → ℂ) (x : ArrayBits n ι) (i : Fin n) (v : Bits ι) :=
  mean fun z => φ (slot i x z v)

theorem step_bound {φ : ArrayBits n ι → ℂ} (h : ∀ x, ‖φ x‖ ≤ 1)
    (x : ArrayBits n ι) (i : Fin n) (v : Bits ι) :
    ‖step φ x i v‖ ≤ 1 :=
  mean_bound fun _ => h _

theorem step_before (φ : ArrayBits n ι → ℂ) (x : ArrayBits n ι) (i : Fin n) :
    step φ x i (x i) = stage φ x i.val := by
  have h (z : ArrayBits n ι) : slot i x z (x i) = spliceAt i.val x z := by
    funext j
    by_cases e : j = i
    · subst j; simp [slot,spliceAt]
    simp only [slot,spliceAt,e,ite_false,Fin.lt_def]
  simp only [step,stage,h]

theorem step_after (φ : ArrayBits n ι → ℂ) (x : ArrayBits n ι) (i : Fin n) :
    mean (step φ x i) = stage φ x (i.val+1) := by
  have h (v : Bits ι) (z : ArrayBits n ι) :
      slot i x z (z i + v) = spliceAt (i.val+1) x (z + Pi.single i v) := by
    funext j
    by_cases e : j=i
    · subst j; simp [slot,spliceAt]
    have hlt : j.val < i.val + 1 ↔ j < i := by omega
    simp only [slot,spliceAt,hlt,Pi.add_apply,Pi.single_eq_of_ne e,add_zero,e,ite_false]
  calc
    _ = mean (fun z => mean (fun v => φ (slot i x z v))) :=
      mean_swap (fun v z => φ (slot i x z v))
    _ = mean (fun z => mean (fun v => φ (slot i x z (z i + v)))) := by
      refine congrArg mean (funext fun z => ?_)
      simpa only [add_comm (z i)] using
        (mean_translate (fun v => φ (slot i x z v)) (z i)).symm
    _ = mean (fun v => mean (fun z => φ (slot i x z (z i + v)))) :=
      mean_swap (fun z v => φ (slot i x z (z i + v)))
    _ = mean (fun _ : Bits ι => stage φ x (i.val+1)) := by
      refine congrArg mean (funext fun v => ?_)
      simp only [h]
      exact mean_translate (fun z => φ (spliceAt (i.val+1) x z)) (Pi.single i v)
    _ = _ := mean_const _

theorem hybrid (φ : ArrayBits n ι → ℂ) (x : ArrayBits n ι) :
    φ x - mean φ =
      ∑ i : Fin n, ∑ a ∈ univ.erase (0 : Bits ι),
        fourier (step φ x i) a * walsh a (x i) := by
  have hlo : stage φ x 0 = φ x := by
    have he (z : ArrayBits n ι) : spliceAt 0 x z = x := by ext j; simp [spliceAt]
    simp only [stage,he,mean_const]
  have hhi : stage φ x n = mean φ := by
    have he (z : ArrayBits n ι) : spliceAt n x z = z := by
      funext j
      simp only [spliceAt, j.isLt,ite_true]
    simp only [stage,he]
  conv_lhs => rw [← hlo,← hhi,← telescoping n (stage φ x)]
  refine sum_congr rfl fun i _ => ?_
  rw [← step_before,← step_after,step_identity]

#print axioms hybrid
#print axioms step_bound
end
end FourSelmer.Replace
