import PublicAmplitude

/-! Split a general displayed test by the same pivot and borrowed supports. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
noncomputable section
open scoped Classical
namespace FourSelmer.Chart.Observe
variable {n h : ℕ} {l k : ℤ}
variable {D : Data n} {G : List ℕ → Finset ℕ}
  {i : Fin n} {v : Bits (Side n)} {t : ℕ → ℕ}

def atom (G : List ℕ → Finset ℕ) (D : Data n) (t : ℕ → ℕ) (l k : ℤ)
    (i : Fin n) (v : Bits (Side n)) (C : Cut n h) (y : Part n h)
    (u : Test n) (m : List ℕ) (p : ℕ) :=
  if hit G D i v C y m p then amp u l k m (t p) p (D m p) i v * phase (D m p) i v else 0

lemma partition_atom (C : Cut n h) (u : Test n) (m : List ℕ) (p : ℕ) :
    (∑ y, atom G D t l k i v C y u m p) =
      if p ∈ G m then amp u l k m (t p) p (D m p) i v * walsh v ((D m p).data i) else 0 := by
  by_cases hg : p ∈ G m
  · by_cases hv : live (D m p) i v
    · simp [atom,hit,hg,hv,phase,direction_phase hv]
    · have hz : amp u l k m (t p) p (D m p) i v = 0 :=
        by_contradiction fun e => hv (live_of_ne e)
      simp [atom,hz,hg]
  · simp [atom,hit,hg]

theorem split_direction {m : List ℕ} {P : Finset ℕ} (hg : G m ⊆ P)
    (C : Cut n h) (u : Test n) (c : ℕ → ℂ) :
    direction G c (readout u l k t D) (actual D) i v m =
      ∑ y, ∑ p ∈ P, c p * atom G D t l k i v C y u m p := by
  rw [sum_comm]
  simp_rw [← mul_sum,partition_atom,mul_ite,mul_zero]
  rw [← sum_filter,show P.filter (fun p => p ∈ G m) = G m by
    ext p; exact mem_filter.trans ⟨And.right,fun h => ⟨hg h,h⟩⟩]
  rfl


#print axioms split_direction
end FourSelmer.Chart.Observe
