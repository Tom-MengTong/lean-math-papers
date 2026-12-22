import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Adaptive principal-minor growth. No symmetry or distributional
assumption on the off-diagonal entries is needed once they are fixed. -/
noncomputable section
namespace FourSelmer.GreedyRank
open Matrix
abbrev Mat (ι : Type) := Matrix ι ι (ZMod 2)
variable {ι κ : Type} [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def put (A : Mat ι) (i : ι) (b : ZMod 2) : Mat ι :=
  Matrix.of fun x y => if x = i ∧ y = i then b else A x y

omit [Fintype κ] [DecidableEq κ] in
lemma keep (A : Mat ι) (i : ι) (f : κ → ι) (h : ∀ a, f a ≠ i) (b : ZMod 2) :
    (put A i b).submatrix f f = A.submatrix f f := by
  ext a c
  simp [put, h a]

def extend (i : ι) (f : κ → ι) : κ ⊕ Unit → ι := Sum.elim f (fun _ => i)

lemma grow (A : Mat ι) (i : ι) (f : κ → ι) (h : ∀ a, f a ≠ i)
    (hu : IsUnit (A.submatrix f f)) :
    ∃ b : ZMod 2, IsUnit ((put A i b).submatrix (extend i f) (extend i f)) := by
  let B : Matrix κ Unit (ZMod 2) := .of fun a _ => A (f a) i
  let C : Matrix Unit κ (ZMod 2) := .of fun _ a => A i (f a)
  let D := C * (A.submatrix f f)⁻¹ * B
  let b := D () () + 1
  refine ⟨b, ?_⟩
  have eq : (put A i b).submatrix (extend i f) (extend i f) =
      fromBlocks (A.submatrix f f) B C (D + 1) := by
    ext x y
    cases x <;> cases y <;> simp [extend, put, h, B, C, b, Subsingleton.elim (α := Unit) _ ()]
  let _ := invertibleOfIsUnitDet _ ((isUnit_iff_isUnit_det _).mp hu)
  rw [eq, isUnit_iff_isUnit_det, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  change IsUnit ((A.submatrix f f).det * (D + 1 - D).det)
  simpa using (isUnit_iff_isUnit_det _).mp hu

omit [Fintype κ] [DecidableEq κ]
variable [Fintype ι]

/-- Exact probability of rank below k when diagonals are resampled in list order.
p i is the probability of zero. -/
def below (p : ι → ℝ) (k : ℕ) : List ι → Mat ι → ℝ
  | [], A => if A.rank < k then 1 else 0
  | i :: l, A => p i * below p k l (put A i 0) + (1-p i) * below p k l (put A i 1)

lemma step {p x y t : ℝ} (hp : 49/100 ≤ p) (hp' : p ≤ 51/100)
    (ht : 0 ≤ t) (hx : x ≤ t) (hy : y ≤ t) (he : x ≤ t/2 ∨ y ≤ t/2) :
    p*x + (1-p)*y ≤ 151/200*t := by
  rcases he with e|e
  · nlinarith [mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.mpr e),
      mul_nonneg (show 0 ≤ 1-p by linarith) (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr hp) ht]
  · nlinarith [mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.mpr hx),
      mul_nonneg (show 0 ≤ 1-p by linarith) (sub_nonneg.mpr e),
      mul_nonneg (sub_nonneg.mpr hp') ht]

end FourSelmer.GreedyRank
