import MatrixReadout

/-! No Fourier mass on a padding bit. A surviving direction points only
from the current position to active *later* endpoints, on each side. -/
open Finset FourSelmer.Flip FourSelmer.Reduction FourSelmer.Replace FourSelmer.TestLaw
noncomputable section
namespace FourSelmer.Chart
variable {a b n : ℕ} {d : Frame n} {i : Fin n}

def edge (e : Fin a ↪o Fin n) (i j : Fin n) : Prop :=
  i ∈ Set.range e ∧ j ∈ Set.range e ∧ i < j

def active (d : Frame n) (i : Fin n) : Side n → Prop :=
  Sum.elim (edge d.left i) (edge d.right i)

def live (d : Frame n) (i : Fin n) (v : Bits (Side n)) :=
  ∀ j, v j ≠ 0 → active d i j

lemma read_congr {e : Fin a ↪o Fin n} {x y : Board n}
    (h : ∀ i j, edge e i j → x i j = y i j) : read e x = read e y := by
  apply Subtype.ext
  ext i j
  have he {i j : Fin a} (hi : i < j) : x (e i) (e j) = y (e i) (e j) :=
    h _ _ ⟨Set.mem_range_self _, Set.mem_range_self _,e.strictMono hi⟩
  simp only [read, Matrix.of_apply]
  split
  · exact he ‹_›
  split
  · exact he ‹_›
  · rfl

lemma decode_congr {x y : Tape n}
    (h : ∀ i j, active d i j → x i j = y i j) :
    decode d.left d.right x = decode d.left d.right y :=
  Prod.ext (congrArg chosen (read_congr (fun i j hj => h i (.inl j) hj)))
    (congrArg chosen (read_congr (fun i j hj => h i (.inr j) hj)))

lemma ignore_inactive {j : Side n} (h : ¬active d i j) (u : Test) (t : ℕ) (z : Tape n) :
    d.probe u t (z + Pi.single i (Pi.single j 1)) = d.probe u t z := by
  have he : decode d.left d.right (z + Pi.single i (Pi.single j 1)) =
      decode d.left d.right z := by
    refine decode_congr ?_
    intro r k hk
    by_cases hr : r=i
    · subst r
      have hn : k ≠ j := by rintro rfl; exact h hk
      simp [Pi.single_eq_of_ne hn]
    · simp [Pi.single_eq_of_ne hr]
  unfold Frame.probe evaluate
  rw [he]

lemma live_of_ne {t : ℕ} {u : Test} {x : Tape n} {v : Bits (Side n)}
    (h : fourier (step (d.probe u t) x i) v ≠ 0) : live d i v := by
  intro j hj
  by_contra he
  exact h (step_absent hj (ignore_inactive he u t))

lemma later_congr {x y : Tape n} (h : ∀ r j, i < r → active d r j → x r j = y r j)
    (u : Test) (t : ℕ) : step (d.probe u t) x i = step (d.probe u t) y i := by
  funext v
  refine congrArg mean (funext fun z => ?_)
  have he : decode d.left d.right (slot i x z v) = decode d.left d.right (slot i y z v) := by
    refine decode_congr fun r j hj => ?_
    rcases lt_trichotomy r i with hl|he|hg
    · simp [slot,hl]
    · subst r; simp [slot]
    · simp only [slot,not_lt_of_ge hg.le,ne_of_gt hg,ite_false]
      exact h r j hg hj
  unfold Frame.probe evaluate
  rw [he]

#print axioms live_of_ne
#print axioms later_congr
end FourSelmer.Chart
