import DirectionSource
import WeightFromMatrices
/-! Partition the surviving Fourier terms. Each term keeps a single pivot
set and two borrowed supports. We reserve the third string for the Fourier
index of the new column. -/
open Finset FourSelmer.Replace
noncomputable section
open scoped Classical
namespace FourSelmer.Chart
variable {n h : ℕ}

abbrev Pivot (n h : ℕ) (t : Fin h.sqrt) := ↥(powersetCard t.val (univ : Finset (Fin n)))
abbrev Part (n h : ℕ) :=
  Σ t : Fin h.sqrt, Pivot n h t × Bits (Fin (t.val+1)) × Bits (Fin (t.val+1))
abbrev Column (y : Part n h) := Bits (Fin (y.1.val+1))
abbrev Item (n h : ℕ) := Σ y : Part n h, Column y

def asTag (z : Item n h) : Tag n h :=
  ⟨z.1.1,z.1.2.1,fun j =>
    if j = 0 then z.1.2.2.1 else if j = 1 then z.1.2.2.2 else z.2,false⟩

def toItem (z : Tag n h) : Item n h :=
  ⟨⟨z.1,z.2.1,z.2.2.1 0,z.2.2.1 1⟩,z.2.2.1 2⟩

theorem asTag_inj : Function.Injective (asTag (n:=n) (h:=h)) := by
  apply Function.LeftInverse.injective (g := toItem)
  rintro ⟨⟨t,H,K,D⟩,e⟩
  simp [asTag,toItem]

/-- A partition of the surviving rows for a single direction. Inside
a part the moving position is fixed for the entire tuple average. -/
structure Cut (n h : ℕ) where
  pos : Part n h → Fin n
  key : List ℕ → ℕ → Part n h

variable {D : Data n} {G : List ℕ → Finset ℕ}
  {i : Fin n} {v : Bits (Side n)} {t : ℕ → ℕ}

def hit (G : List ℕ → Finset ℕ) (D : Data n) (i : Fin n) (v : Bits (Side n))
    (C : Cut n h) (y : Part n h) (m : List ℕ) (p : ℕ) : Prop :=
  p ∈ G m ∧ C.key m p = y ∧ live (D m p) i v

def amplitude (d : Frame n) (s : ℕ) (u : Test) (i : Fin n)
    (v : Bits (Side n)) :=
  fourier (step (d.probe u s) d.data i) v

theorem amp_le (d : Frame n) (s : ℕ) {u : Test} (hu : bounded u) :
    ‖amplitude d s u i v‖ ≤ 1 :=
  fourier_bound (step_bound (d.probe_bound hu s) _ _) _

def phase (d : Frame n) (i : Fin n) (v : Bits (Side n)) :=
  sgn ((first d.B).val (src d.left (L v)) (dst d.left i)) *
  sgn ((second d.B).val (src d.right (R v)) (dst d.right i))

def atom (G : List ℕ → Finset ℕ) (D : Data n) (t : ℕ → ℕ)
    (i : Fin n) (v : Bits (Side n)) (C : Cut n h) (y : Part n h)
    (u : Test) (m : List ℕ) (p : ℕ) :=
  if hit G D i v C y m p then amplitude (D m p) (t p) u i v * phase (D m p) i v else 0

lemma partition_atom (C : Cut n h) (u : Test) (m : List ℕ) (p : ℕ) :
    (∑ y, atom G D t i v C y u m p) =
      if p ∈ G m then amplitude (D m p) (t p) u i v * walsh v ((D m p).data i) else 0 := by
  by_cases hg : p ∈ G m
  · by_cases hv : live (D m p) i v
    · simp [atom,hit,hg,hv,phase,direction_phase hv]
    · have hz : amplitude (D m p) (t p) u i v = 0 :=
        by_contradiction fun e => hv (live_of_ne e)
      simp [atom,hz,hg]
  · simp [atom,hit,hg]

theorem split_direction {m : List ℕ} {P : Finset ℕ} (hg : G m ⊆ P)
    (C : Cut n h) (u : Test) (c : ℕ → ℂ) :
    direction G c (readout t D u) (actual D) i v m =
      ∑ y, ∑ p ∈ P, c p * atom G D t i v C y u m p := by
  rw [sum_comm]
  simp_rw [← mul_sum,partition_atom,mul_ite,mul_zero]
  rw [← sum_filter,show P.filter (fun p => p ∈ G m) = G m by
    ext p; exact mem_filter.trans ⟨And.right,fun h => ⟨hg h,h⟩⟩]
  rfl

#print axioms asTag_inj
#print axioms split_direction
end FourSelmer.Chart
