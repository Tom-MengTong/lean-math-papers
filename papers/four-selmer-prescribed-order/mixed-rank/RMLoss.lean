import RMCommon
/-! Test a prescribed support of a vector in the left kernel.
Selecting a row costs a half, and activates its diagonal test.
Skipping a present row costs a half, skipping an absent one costs one. -/
open Finset FourSelmer.Replace
namespace FourSelmer.Diag
noncomputable section
open scoped Classical
variable {a : ℕ}

lemma zrange [NeZero a] (f : ZMod a → ℝ) :
    ∑ x ∈ range a, f x = ∑ x, f x := by
  refine sum_bij' (fun x _ => (x:ZMod a)) (fun y _ => y.val)
    (fun _ _ => mem_univ _) (fun y _ => mem_range.mpr y.val_lt) ?_
    (fun y _ => ZMod.natCast_zmod_val y) (fun _ _ => rfl)
  exact fun x hx => ZMod.val_natCast_of_lt (mem_range.mp hx)

def takeW (e : Entry a) (t : Bit) (x : ZMod a) : ℝ :=
  if e.row x ∧ (e.col x → e.diag x = t) then 1/2 else 0

def skipW (e : Entry a) (x : ZMod a) : ℝ := if e.row x then 1/2 else 1

lemma skip_nn (e : Entry a) (x : ZMod a) : 0 ≤ skipW e x := by
  unfold skipW; split <;> norm_num
lemma take_nn (e : Entry a) (t : Bit) (x : ZMod a) : 0 ≤ takeW e t x := by
  unfold takeW; split <;> norm_num

lemma loss_eq (e : Entry a) (t : Bit) (x : ZMod a) :
    takeW e t x + skipW e x = 1 - if loss e t x then 1/2 else 0 := by
  by_cases h : e.row x
  · by_cases g : e.col x
    · by_cases k : e.diag x = t <;> norm_num [takeW,skipW,loss,h,g,k]
    · norm_num [takeW,skipW,loss,h,g]
  · norm_num [takeW,skipW,loss,h]

def skipMass (e : Entry a) := ∑ x ∈ range a, skipW e x
def budget (e : Entry a) := 31/32*(a:ℝ) - skipMass e

theorem take_le [NeZero a] {e : Entry a} (he : Rich e) (t : Bit) :
    ∑ x ∈ range a, takeW e t x ≤ budget e := by
  have h : (a:ℝ) ≤ 16*((univ.filter (loss e t)).card:ℝ) := by exact_mod_cast he t
  rw [budget,skipMass,le_sub_iff_add_le,←sum_add_distrib]
  rw [zrange (fun x => takeW e t x + skipW e x)]
  simp only [loss_eq,sum_sub_distrib,←sum_filter,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  linarith

lemma budget_nn [NeZero a] {e : Entry a} (he : Rich e) : 0 ≤ budget e :=
  le_trans (b:=∑ x ∈ range a, takeW e 0 x) (sum_nonneg fun _ _ => take_nn _ _ _) (take_le he 0)

#print axioms take_le
end
end FourSelmer.Diag
