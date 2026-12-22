import QRecover
/-! Recover the literal sum on the interval, with the endpoint 2P
included. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {l R : ℕ} [NeZero l] [NeZero R]

def line (P n : ℕ) (h : ℤ) (a : (ZMod l)ˣ) (s : ZMod R) (β : ℝ) :=
  ∑ x ∈ initialBlock P n, localTerm h a s x * E (β*h*(x:ℝ)^2)

lemma wave_eq (P n : ℕ) (h : ℤ) (β θ : ℝ) :
    cutWave P n h β θ = ∑ x ∈ initialBlock P n, E (θ*x) * E (β*h*(x:ℝ)^2) := by
  unfold cutWave pulse initialBlock
  refine sum_bij' (fun j _ => (j:ℤ)-2*P) (fun x _ => (x+2*P).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Ico.mpr (by omega)
  · intro x hx
    simp only [mem_Ico] at hx
    exact mem_range.mpr (by omega)
  · intro i _; omega
  · intro x hx; simp only [mem_Ico] at hx; omega
  · intro i _
    rw [atom,←E_add]
    congr 1
    push_cast
    ring

lemma normalize_line (P n : ℕ) (h : ℤ) (a : (ZMod l)ˣ) (s : ZMod R) (β : ℝ) :
    (∑ v : ZMod R, ∑ c : ZMod l, slot h a s v c * cutWave P n h β (freq v c)) =
      ((R:ℂ)*l) * line P n h a s β := by
  simp only [wave_eq,mul_sum]
  conv_lhs =>
    arg 2
    ext v
    rw [sum_comm]
  rw [sum_comm,line,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [←mul_assoc,←sum_mul]
  rw [recover]

#print axioms normalize_line
end
end FourSelmer.Arc.Expand
