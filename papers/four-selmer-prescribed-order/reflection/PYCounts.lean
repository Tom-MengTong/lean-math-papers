import PYColor

/-! An effective bound for the signed count, with both signs at once.
No limiting path law is used. -/
noncomputable section
open Finset Real FourSelmer.Sieve FourSelmer.Change FourSelmer.Walk
namespace FourSelmer.Reflection

variable {B : ℕ} {g : ℤ → Path} {b : Parity}

def signAt (g : ℤ → Path) (d : ℤ) : ℝ := if bit g d then -1 else 1
def costB (B : ℕ) : ℝ := (cells B).card * ((↑(4*B:ℕ):ℝ)+1)

lemma cancellation (L : Level B) (q : ratio B b = 1/2) :
    ∑ i ∈ cells B, Sieve.weight B i * signal b i = 0 := by
  have k (i : Index) : Sieve.weight B i * signal b i =
      2 * evenWeight B b i - Sieve.weight B i := by
    cases e : b i <;> simp [signal,evenWeight,e];ring
  rw [ratio,div_eq_iff (mass_pos L).ne',mass] at q
  simp only [k,sum_sub_distrib,← Finset.mul_sum]
  linarith only [q]

theorem free (L : Level B) (r : Reverses B g) (H : ℕ) :
    |∑ s ∈ sfBox H, signAt g (value s)| ≤ costB B * √(H:ℝ) := by
  obtain ⟨b,h,q⟩ := assign L r
  let f (i : Index) := (cluster B i (H/a i)).card
  have a1 : ∑ s ∈ sfBox H, signAt g (value s) =
      ∑ i ∈ cells B, (f i:ℝ) * signal b i := by
    rw [sum_cells L H (fun s => signAt g (value s))]
    refine sum_congr rfl (fun i t => ?_)
    unfold f
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro x u
    have p := cluster_mem.mp u
    exact congrArg (fun j : Bool => if j then (-1:ℝ) else 1)
      (h i t x (cluster_mem.mpr ⟨⟨p.1.1,le_rfl⟩,p.2⟩))
  let F (i : Index) := ((f i:ℝ)-coefficient B H * H * Sieve.weight B i)*signal b i
  have a2 : ∑ i ∈ cells B, F i = ∑ s ∈ sfBox H, signAt g (value s) := by
    simp only [F,sub_mul,mul_assoc (coefficient B H * H) (Sieve.weight B _) _,
      sum_sub_distrib,← Finset.mul_sum,cancellation L q,mul_zero,sub_zero,a1]
  rw [← a2]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ cells B, ((↑(4*B:ℕ):ℝ)+1)*√(H:ℝ) := by
      refine sum_le_sum (fun i t => ?_)
      have a3 : |signal b i| = 1 := by cases p : b i <;> simp [signal,p]
      unfold F
      rw [abs_mul,a3,mul_one]
      exact cell_weight L t H
    _ = _ := by rw [sum_const,nsmul_eq_mul,costB,mul_assoc]

#print axioms free
end FourSelmer.Reflection
