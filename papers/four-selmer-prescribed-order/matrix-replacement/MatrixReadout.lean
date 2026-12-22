import PairedBlocks
import ScoreBridge

/-! A row of arithmetic data, before doing any averaging. The test sees t.
The stored pairing supplies both internal matrices and the mixed map. -/
open Finset Module FourSelmer.Flip FourSelmer.Reduction FourSelmer.Replace
  FourSelmer.Sample FourSelmer.TestLaw
noncomputable section
namespace FourSelmer.Chart

structure Frame (n : ℕ) where
  a : ℕ
  b : ℕ
  left : Fin a ↪o Fin n
  right : Fin b ↪o Fin n
  B : Form a b

abbrev Test := ℕ → ℕ → ℕ → ℂ
def bounded (u : Test) := ∀ t r k, ‖u t r k‖ ≤ 1

namespace Frame
variable {n : ℕ} (d : Frame n)
def records (x : Row) := x.r = d.a+d.b ∧ 2^x.j = Nat.card (radical d.B)
def dim := d.a+d.b
def rank := finrank F (LinearMap.range (mixed d.B).flip)
def data := entries d.left d.right d.B
def probe (u : Test) (t : ℕ) := evaluate d.left d.right (mixed d.B) (u t d.dim)
def expense : ℝ := min 2
  (4/3*(2:ℝ)⁻¹^(d.b/2) + 2*2*(2:ℝ)⁻¹^d.rank + 2*3*(2:ℝ)⁻¹^(d.b/2))

lemma expense_nonneg : 0 ≤ d.expense := by unfold expense; positivity

lemma exact_probe {x : Row} (hx : d.records x) (u : Test) (t : ℕ) :
    d.probe u t d.data = u t x.r (2^x.j) := by
  rw [probe,data,tape_value,dim,hx.1,hx.2]

lemma probe_bound {u : Test} (hu : bounded u) (t : ℕ) (z : Tape n) :
    ‖d.probe u t z‖ ≤ 1 := hu _ _ _

lemma to_score {t s : ℕ} (he : d.dim = Signs.shifted t s)
    {u : Test} (hu : bounded u) :
    ‖mean (d.probe u t) - Signs.test t (u t) s‖ ≤ d.expense := by
  rw [Signs.test,← he]
  refine le_min ?_ ?_
  · exact (norm_sub_le _ _).trans (by
      linarith [mean_bound (d.probe_bound hu t),model_norm d.dim _ (hu t d.dim)])
  · exact tape_kernel _ _ _ _ (hu _ _) (d.b/2) (by omega)

lemma cheap {c : ℕ} (hb : 2*c ≤ d.b) (hr : c ≤ d.rank) :
    d.expense ≤ 12*(2:ℝ)⁻¹^c := by
  have he {k : ℕ} (h : c ≤ k) : (2:ℝ)⁻¹^k ≤ (2:ℝ)⁻¹^c :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  refine (min_le_right _ _).trans ?_
  linarith [he hr,he (k:=d.b/2) (by omega),show (0:ℝ) ≤ 2⁻¹^c by positivity]

end Frame

variable {n : ℕ} {u : Test}
abbrev Data (n : ℕ) := List ℕ → ℕ → Frame n

def readout (t : ℕ → ℕ) (D : Data n) (u : Test) (l : List ℕ) (p : ℕ) :=
  (D l p).probe u (t p)
def actual (D : Data n) (l : List ℕ) (p : ℕ) := (D l p).data

def reference (t : ℕ → ℕ) (x : ℕ → ℕ → Row) (o : ℕ) (l k : ℤ) (u : Test) (p d : ℕ) :=
  u (t p) (x p d).r (2^(x p d).j) - Signs.test (t p) (u (t p)) (Signs.scoreAt l k d (o+p))

def cost (P : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data n) (m : List ℕ) :=
  2*((P \ G m).card:ℝ) + ∑ p ∈ G m, (D m p).expense

structure Matches (P Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data n)
    (t : ℕ → ℕ) (x : ℕ → ℕ → Row) (o : ℕ) (l k : ℤ) : Prop where
  subset : ∀ m ∈ tuples n Q, G m ⊆ P
  read : ∀ m ∈ tuples n Q, ∀ p ∈ G m, (D m p).records (x p (twist m))
  score : ∀ m ∈ tuples n Q, ∀ p ∈ G m,
    (D m p).dim = Signs.shifted (t p) (Signs.scoreAt l k (twist m) (o+p))

#print axioms Frame.exact_probe
#print axioms Frame.to_score
#print axioms Frame.cheap
end FourSelmer.Chart
