import NTShape
import NRTransfer

/-! Actual integer samples at a given group order. -/
open Finset Filter Topology FourSelmer.Pure FourSelmer.Natural
open FourSelmer.Sample FourSelmer.Walk FourSelmer.Sieve FourSelmer.Change
noncomputable section
open scoped Classical
namespace FourSelmer.Compare

def draws (X : ℤ → Row) (sf : Bool) (H m : ℕ) : Finset ℤ :=
  (points sf H).filter fun d => (X d).order = 4^(m+1)

def frequency (s : Finset ℤ) (p : ℤ → Prop) : ℝ :=
  ((s.filter p).card:ℝ) / s.card

def groupLaw (X : ℤ → Row) (sf : Bool) (H m : ℕ) (S : Set ℕ) :=
  frequency (draws X sf H m) fun d => HasType (X d) m S

def elementaryRate (X : ℤ → Row) (sf : Bool) (H m : ℕ) :=
  frequency (draws X sf H m) fun d => Elementary (X d)

def lengthLaw (X : ℤ → Row) (sf : Bool) (H m : ℕ) (S : Set ℕ) :=
  frequency (draws X sf H m) fun d => (X d).j ∈ S

def Matched (X : ℤ → Row) (g : ℤ → Path) :=
  ∀ d, d ≠ 0 → Encodes (X d) (g d 0) (g d 1)

variable {X : ℤ → Row} {g : ℤ → Path} (w : Matched X g)
    (sf : Bool) (H m : ℕ)

lemma empirical (sf : Bool) (g : ℤ → Path) (H : ℕ) (U : Set (ℕ × ℕ)) :
    ranks sf g H U = frequency (points sf H) (fun k => pair (g k) ∈ U) := by
  rw [ranks,project,sample,Walk.count,Finset.sum_boole,frequency]
  rfl

lemma empirical_pos (sf : Bool) {H : ℕ} (v : 0 < H) :
    0 < ((points sf H).card:ℝ) := by
  rw [card_eq]
  cases sf
  · rw [show pairs false H = signedBox H from rfl,signed_card]
    positivity
  exact lt_of_lt_of_le (by positivity) (size_sf H).1

include w
lemma denominator :
    ranks sf g H (select m Set.univ) =
      ((draws X sf H m).card:ℝ)/(points sf H).card := by
  rw [empirical,frequency,draws]
  congr 3
  apply filter_congr
  intro d h
  simp only [pair,Natural.select,Set.mem_ofPred_eq,Set.mem_univ,and_true]
  exact (w d (points_mem.mp h).1.1).order.symm

lemma numerator (S : Set ℕ) :
    ranks sf g H (select m S) =
      (((draws X sf H m).filter fun d => HasType (X d) m S).card:ℝ)/(points sf H).card := by
  rw [empirical,frequency,draws,filter_filter]
  congr 3
  apply filter_congr
  exact fun d h => ((w d (points_mem.mp h).1.1).probe m S).symm

theorem group_eq {N : ℕ} (p : 0 < N) :
    conditional (ranks sf g N) m = groupLaw X sf N m := by
  funext S
  rw [conditional,numerator w,denominator w,div_div_div_cancel_right₀
    (empirical_pos sf p).ne']
  rfl

theorem draws_pos (p : 0 < ranks sf g H (select m Set.univ)) :
    (draws X sf H m).Nonempty := by
  rw [denominator w] at p
  by_contra u
  simp [not_nonempty_iff_eq_empty.mp u] at p

#print axioms group_eq
#print axioms draws_pos
end FourSelmer.Compare
