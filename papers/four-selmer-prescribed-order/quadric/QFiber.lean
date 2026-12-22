import QNormalize
import QRectangle
/-! Exact reconstruction of the actual weighted fibers of cN_A+dN_B=b.
The mesh may be oversized. Its cost cancels on normalization. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Arc.Farey
noncomputable section
variable {P M : ℕ}
lemma sweep_sum {α : Type} (P M : ℕ) (s : Finset α) (f : α → ℝ → ℂ) :
    sweep P M (fun t => ∑ x ∈ s, f x t) = ∑ x ∈ s, sweep P M (f x) := by
  unfold sweep
  rw [sum_comm (s:=s)]
  apply sum_congr rfl
  intro x _
  rw [sum_add_distrib,sum_comm (s:=range (upper M x)),sum_comm (s:=range (lower M x))]

lemma sweep_mul (P M : ℕ) (f : ℝ → ℂ) (z : ℂ) :
    sweep P M (fun t => f t*z) = sweep P M f * z := by
  simp only [sweep,sum_mul,add_mul]

def signal (G : Rect) (w : Pt → ℂ) (t : ℝ) : ℂ :=
  ∑ x ∈ G.cube, E (((G.value x-G.b:ℤ):ℝ) * t) * w x

theorem exact_signal (G : Rect) (h : 0 < G.P) :
    ∃ N : ℕ, 0 < N ∧ Grid G.P (N * G.P^2) ∧
      ∀ w : Pt → ℂ, sweep G.P (N * G.P^2) (signal G w) =
        (size G.P (N * G.P^2):ℂ) * ∑ x ∈ G.T, w x := by
  obtain ⟨N,hn,hb,g⟩ := mesh_exists h
    (∑ x ∈ G.cube, (G.value x-G.b).natAbs)
  refine ⟨N,hn,g,fun w => ?_⟩
  unfold signal
  rw [sweep_sum G.P _ _ (fun x t => E (((G.value x-G.b:ℤ):ℝ) * t) * w x),
    Rect.T,sum_filter,mul_sum]
  apply sum_congr rfl
  intro x hx
  have hbound : (G.value x-G.b).natAbs < N*G.P^2 :=
    lt_of_le_of_lt (single_le_sum (f:=fun x => (G.value x-G.b).natAbs)
      (fun _ _ => Nat.zero_le _) hx) hb
  rw [sweep_mul,g.detect _ hbound]
  simp only [sub_eq_zero]
  split <;> simp

#print axioms exact_signal
end
end FourSelmer.Arc.Farey
