import VLAtom

/-! The error for an arbitrary test is exactly the sum of its values
against the deviations of individual observable outcomes. -/
noncomputable section
open Finset FourSelmer.Replace FourSelmer.Sample FourSelmer.NormGrid
open scoped Classical
namespace FourSelmer.Chart.Observe

variable {n : ℕ} {G : List ℕ → Finset ℕ} {D : Data n}
  {t : ℕ → ℕ} {l k : ℤ} {m : List ℕ} {p : ℕ}

theorem gap_atoms (hp : p ∈ G m) (u : Test n) :
    ∑ o ∈ outcomes l k m G D t, unpack u o * gap (hit o) l k m (t p) p (D m p) =
      gap u l k m (t p) p (D m p) := by
  have e := eval_atoms (D:=D) (t:=t) (l:=l) (k:=k) hp u
  simp only [← recover, mul_sub, sum_sub_distrib, e, mean, ← mul_div_assoc,
    ← sum_div, mul_sum]
  rw [sum_comm]
  simp only [e]

def deviation (G : List ℕ → Finset ℕ) (D : Data n) (t : ℕ → ℕ) (l k : ℤ)
    (c : ℕ → ℂ) (m : List ℕ) (o : Outcome n) : ℂ :=
  ∑ p ∈ G m, c p * gap (hit o) l k m (t p) p (D m p)

theorem expand_cells (u : Test n) (c : ℕ → ℂ) :
    ∑ o ∈ outcomes l k m G D t, unpack u o * deviation G D t l k c m o =
      ∑ p ∈ G m, c p * gap u l k m (t p) p (D m p) := by
  simp only [deviation, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  simp_rw [mul_left_comm (unpack u _) (c p), ← mul_sum]
  rw [gap_atoms hp]

#print axioms expand_cells
end FourSelmer.Chart.Observe
