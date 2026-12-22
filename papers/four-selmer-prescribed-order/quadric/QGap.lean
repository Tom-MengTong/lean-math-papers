import QSame
/-! Subtract two good classes before taking absolute values. The
truncation is retained inside the sum over units. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
open scoped Classical
variable {l R : ℕ} [NeZero l] [NeZero R] {G : Rect}
def off (G : Rect) (v : Vec4 R) (c : Vec4 l) (β : ℝ) :=
  if ground v c then (0:ℂ) else arch G β v c

def remTerm (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (β : ℝ) :=
  ∑ v, ∑ c, raw G a s v c * off G v c β

lemma decompose (G : Rect) (a : (ZMod l)ˣ) (s : Vec4 R) (β : ℝ) :
    ((R:ℂ)*l)^4 * Farey.signal G (address s) (posZ (a:ZMod l)+β) =
      targetPhase G β * ((∑ v, ∑ c, atZero G a s v c β) + remTerm G a s β) := by
  rw [frequency,remTerm,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  unfold atZero off
  split <;> simp

lemma rem_gap (hr : G.reg R) {s t : Vec4 R}
    (hs : G.good s) (ht : G.good t) (a : (ZMod l)ˣ) (β : ℝ) :
    ((R:ℂ)*l)^4 * (Farey.signal G (address s) (posZ (a:ZMod l)+β) -
      Farey.signal G (address t) (posZ (a:ZMod l)+β)) =
      targetPhase G β * (remTerm G a s β - remTerm G a t β) := by
  rw [mul_sub,decompose,decompose,zero_same hr hs ht,←mul_sub,add_sub_add_left_eq_sub]

open Farey
def rest (G : Rect) (M : ℕ) (q : Den G.P) (b : Bool) (j : ℕ) (s : Vec4 R) :=
  ∑ v, ∑ c : Vec4 q.val,
    mark s v * trimmed M q b j (Residue.transform G c) * off G v c (offset M j b)

lemma rest_formula (G : Rect) (M : ℕ) (q : Den G.P) (b : Bool) (j : ℕ) (s : Vec4 R) :
    trimmed M q b j (fun a => remTerm G a s (offset M j b)) =
      rest G M q b j s := by
  unfold rest trimmed remTerm
  simp only [mul_sum,sum_mul,←sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro a _
  rfl

theorem slice_gap (hr : G.reg R) {s t : Vec4 R} (hs : G.good s) (ht : G.good t)
    (M : ℕ) (q : Den G.P) (b : Bool) (j : ℕ) :
    ((R:ℂ)*q.val)^4 * (sliceSum M q b j (signal G (address s)) -
      sliceSum M q b j (signal G (address t))) =
      targetPhase G (offset M j b) * (rest G M q b j s - rest G M q b j t) := by
  rw [←rest_formula,←rest_formula]
  unfold trimmed sliceSum
  simp only [←sum_filter,←sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun a _ => rem_gap hr hs ht a _

#print axioms slice_gap
end
end FourSelmer.Arc.Expand
