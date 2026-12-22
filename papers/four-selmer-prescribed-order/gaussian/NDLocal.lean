import NDLog
import FiberMean

/-! A single finite population with uniform counting measure. -/
open Finset Real FourSelmer.Fibers FourSelmer.Signs FourSelmer.Sample
noncomputable section
namespace FourSelmer.Gaussian

variable {J : Type} {S : Finset J} {h : ℕ} {A : ℝ}

def countHigh (h : ℕ) (S : Finset J) (t : J → ℕ) : ℝ :=
  ∑ i ∈ S, if high h (t i) then (1:ℝ) else 0

structure LocalLaw (A : ℝ) (h : ℕ) (S : Finset J) (x : J → Row) (t : J → ℕ) : Prop where
  proofData : Accurate A h
  card : 0 < S.card
  actual : ∀ i ∈ S, (x i).valid
  positive : ∀ i ∈ S, 1 ≤ t i
  tests : Near h (mass S) (fun i => x i.val) (mass S) (fun i => t i.val) (saving h (goal A))
  tails : tailMass h (mass S) (fun i => t i.val) ≤ saving h (goal A)
  orders : ∀ m, centralOrder A h m →
    Result A h m (mass S) (fun i => x i.val) (shiftedMain h m (mass S) (fun i => t i.val))

lemma normalized (hp : 0 < S.card) : ∑ i, mass S i = 1 := by
  simp [mass,mul_inv_cancel₀ (by exact_mod_cast hp.ne' : (S.card:ℝ) ≠ 0)]

lemma tail_count (h : ℕ) (S : Finset J) (t : J → ℕ) :
    tailMass h (mass S) (fun i => t i.val) = countHigh h S t / S.card := by
  rw [tailMass,countHigh,sum_div]
  let f := fun i : J => (if high h (t i) then (1:ℝ) else 0) / S.card
  rw [←sum_coe_sort S f]
  refine sum_congr rfl (fun i _ => ?_)
  unfold f mass
  split <;> simp

theorem local_of_sum (H : Accurate A h) (hp : 0 < S.card) {x : J → Row} {t : J → ℕ}
    (hv : ∀ j ∈ S, (x j).valid) (lt : ∀ j ∈ S, 1 ≤ t j)
    (ht : countHigh h S t ≤ saving h (goal A) * S.card)
    (e : ∀ u : ℕ → ℕ → ℂ, (∀ r n, ‖u r n‖ ≤ 1) →
      ‖∑ j ∈ S, (u (x j).r (2^(x j).j)-target h (t j) u)‖ ≤ saving h (goal A)*S.card) :
    LocalLaw A h S x t := by
  have p : 0 < (S.card:ℝ) := by exact_mod_cast hp
  have d : Near h (mass S) (fun i => x i.val) (mass S) (fun i => t i.val)
      (saving h (goal A)*S.card/S.card) :=
    fiber_mean (x:=fun _ : Unit => x) (t:=fun _ => t) (i:=()) (D:=S) (h:=h) e
  rw [mul_div_cancel_right₀ _ p.ne'] at d
  have tail : tailMass h (mass S) (fun i => t i.val) ≤ saving h (goal A) := by
    rwa [tail_count,div_le_iff₀ p]
  exact ⟨H,hp,hv,lt,d,tail,condition H (fun i => hv _ i.property)
    (fun i => by unfold mass;positivity) (normalized hp) (fun i => lt _ i.property) d le_rfl tail⟩

#print axioms local_of_sum
end FourSelmer.Gaussian
