import RZEstimate
import RMSample

/-! Put the exceptional set in the actual interval with an explicit
constant depending only on the fixed scale. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid FourSelmer.Chart
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag.Window
variable {X A : ℝ} {l k : ℤ} {P Q B : Finset ℕ} {h n j : ℕ} {m : List ℕ}
    {ν : Bool}

def Tail (P : Finset ℕ) (X A : ℝ) (l k : ℤ) (h : ℕ) (m : List ℕ)
    (D : Data (n+1)) : Prop :=
    ∃ T : Finset ℕ, T ⊆ range (⌈A*X⌉₊+1) ∧
    (T.card:ℝ) ≤ (69*(A+3))*X*exp (-√(h:ℝ)/2) ∧
    ∀ p ∈ range (⌈A*X⌉₊+1), p ∉ T →
      Band m h p ∧ Band m h (l*(p:ℤ)+k) ∧
      (p ∈ good P l k h m → h ≤ 20*(D m p).rank)

theorem affine (ha : A < X) (hh : 65536 ≤ h)
    (z : Range X A h j) (a : AffineSample B P l k A X)
    (d : Scope P Q l k h) (old : Place.Old Q l k) (big : ∀ q ∈ Q, 34 ≤ q)
    (low' : ∀ p ∈ P, X ≤ A*affineValue l k p)
    (hm : m ∈ tuples (n+1) Q) (hn : n+1 = 2*h)
    (D : Data (n+1)) (rule : HonestRows P Q h ν l k D) :
    Tail P X A l k h m D := by
  obtain ⟨hP,hd⟩ := extent z a d hm hn
  obtain ⟨T,s,t,u⟩ := fixed d old hm big hP (width_pos z.hf ha low') D rule hh hn
  refine ⟨T,s,t.trans ?_,u⟩
  have x := z.hx
  have y : 0 ≤ A*X := mul_nonneg (zero_le_one.trans z.hf) (zero_le_one.trans x)
  have b : ((⌈A*X⌉₊+1:ℕ):ℝ) + twist m ≤ (A+3)*X := by
    push_cast
    linarith [Nat.ceil_lt_add_one y]
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 69 * exp (-√(h:ℝ)/2))).trans_eq ?_
  ring

#print axioms affine
end FourSelmer.Diag.Window
