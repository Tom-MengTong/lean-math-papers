import PublicTest

/-! Invisibility of padding still holds with a tuple-dependent test. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
noncomputable section
namespace FourSelmer.Chart.Observe
variable {n h : ℕ} {d d' : Frame n} {i : Fin n} {v : Bits (Side n)}
  {l k : ℤ} {m : List ℕ} {s p p' : ℕ} {Q : Finset ℕ}

def amp (u : Test n) (l k : ℤ) (m : List ℕ) (s p : ℕ) (d : Frame n) (i : Fin n)
    (v : Bits (Side n)) :=
  fourier (step (probe u l k m s p d.view) d.data i) v

theorem amp_le {u : Test n} (hu : bounded u) :
    ‖amp u l k m s p d i v‖ ≤ 1 :=
  fourier_bound (step_bound (fun z => hu m s (p % twist m) (cols l k m s p) d.view
    (see d.view z)) _ _) _

theorem live_of_ne {u : Test n} (a : amp u l k m s p d i v ≠ 0) : live d i v := by
  intro j hj
  by_contra hn
  refine a (step_absent hj (fun z => ?_))
  apply congrArg (u m s (p % twist m) (cols l k m s p) d.view)
  refine decode_congr (d:=d) ?_
  intro r k hk
  by_cases hr : r=i
  · subst r
    have h : k ≠ j := by rintro rfl; exact hn hk
    simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hr]

lemma amp_eq (u : Test n) (hq : Pool8 h Q) (hm : m ∈ tuples n Q)
    (a : agree i d d') (e : Same l k s m p p') (v : Bits (Side n)) :
    amp u l k m s p d i v = amp u l k m s p' d' i v := by
  obtain ⟨hr,hc⟩ := address hq hm e
  have he : probe u l k m s p' d'.view = probe u l k m s p d.view := by
    rw [← a.1]; funext z; unfold probe; rw [hr,hc]
  unfold amp
  rw [he]
  refine congrArg (fun f => fourier f v) (funext fun w => ?_)
  refine congrArg mean (funext fun z => ?_)
  apply congrArg (u m s (p % twist m) (cols l k m s p) d.view)
  refine decode_congr (d:=d) fun r j hj => ?_
  rcases lt_trichotomy r i with hl|he|hg
  · simp [slot,hl]
  · subst r; simp [slot]
  · simp only [slot,not_lt_of_ge hg.le,ne_of_gt hg,ite_false]
    exact a.2 r j hg hj

#print axioms live_of_ne
#print axioms amp_eq
end FourSelmer.Chart.Observe
