import NUEvents

/-! Every group in the fibre has exactly one of the prescribed
isomorphism types. The coordinate j is its number of C4 factors. -/
open Finset Filter Topology FourSelmer.Pure FourSelmer.Natural
open FourSelmer.Sample FourSelmer.Walk FourSelmer.Sieve FourSelmer.Change
noncomputable section
open scoped Classical
namespace FourSelmer.Compare

variable {X : ℤ → Row} {g : ℤ → Path} {sf : Bool} {H m : ℕ}
    (w : Matched X g)

lemma draw_mem {d : ℤ} (v : d ∈ draws X sf H m) :
    d≠0 ∧ (X d).order=4^(m+1) :=
  ⟨(points_mem.mp (mem_filter.mp v).1).1.1,(mem_filter.mp v).2⟩

include w

theorem draws_type {d : ℤ} (v : d ∈ draws X sf H m) :
    ∃! k, k ≤ m ∧ Nonempty ((X d).S₄ ≃+ GroupType.shape (2+2*k) (m-k)) := by
  obtain ⟨p,o⟩ := draw_mem v
  have e := w d p
  have a := e.order.mp o
  have b : g d 0-m ≤ m := by omega
  exact ⟨_,⟨b,(e.isType o b).mpr rfl⟩,fun _ z => ((e.isType o z.1).mp z.2).symm⟩

theorem event_iff {d : ℤ} (v : d ∈ draws X sf H m) (S : Set ℕ) :
    HasType (X d) m S ↔ g d 0 - m ∈ S := by
  obtain ⟨p,o⟩ := draw_mem v
  have e := w d p
  have b := e.probe m S
  simpa only [o,e.order.mp o,true_and] using b

theorem elementary_eq (sf : Bool) (H m : ℕ) :
    elementaryRate X sf H m = groupLaw X sf H m {m} := by
  have h : (draws X sf H m).filter (fun d => Elementary (X d)) =
      (draws X sf H m).filter (fun d => HasType (X d) m {m}) := by
    apply filter_congr
    intro d v
    obtain ⟨p,o⟩ := draw_mem v
    have e := w d p
    have a := e.order.mp o
    rw [event_iff w v,e.elementary,Set.mem_singleton_iff]
    have b := e.small
    omega
  rw [elementaryRate,groupLaw,frequency,frequency,h]

theorem length_eq (sf : Bool) (H m : ℕ) (S : Set ℕ) :
    lengthLaw X sf H m S = groupLaw X sf H m (reverseEvent m S) := by
  have h : (draws X sf H m).filter (fun d => (X d).j ∈ S) =
      (draws X sf H m).filter (fun d => HasType (X d) m (reverseEvent m S)) := by
    apply filter_congr
    intro d v
    obtain ⟨p,o⟩ := draw_mem v
    have e := w d p
    have a := e.order.mp o
    have b := e.small
    rw [event_iff w v,e.index.2]
    change g d 1 ∈ S ↔ m - (g d 0-m) ∈ S
    rw [show m-(g d 0-m)=g d 1 by omega]
  rw [lengthLaw,groupLaw,frequency,frequency,h]

theorem byJ_eq (sf : Bool) (p : 0 < H) (m : ℕ) :
    byJ (ranks sf g H) m = lengthLaw X sf H m := by
  funext S
  rw [byJ,group_eq w sf m p,length_eq w]

#print axioms draws_type
#print axioms elementary_eq
#print axioms byJ_eq
end FourSelmer.Compare
