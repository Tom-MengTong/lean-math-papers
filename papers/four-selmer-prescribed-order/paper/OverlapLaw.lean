import OverlapCost
import TwistOverlap

/-! The overlap estimate is uniform even if one product is fixed.
The denominator is the number of products, not the tuple count. -/
open Real Finset Filter
namespace FourSelmer
noncomputable section
variable {n h : ℕ} {Q D : Finset ℕ}

def overlaps (D : Finset ℕ) := D.sigma (collisions D)

theorem collision_fixed (hh : 512 ≤ h) (hn : n+1 ≤ 2*h) (H : Statistics h Q)
    (hl : exp (159/2*(h:ℝ)) ≤ Q.card) {d : ℕ} (hd : d ∈ twists (n+1) Q) :
    ((collisions (twists (n+1) Q) d).card:ℝ) ≤ exp (-77*(h:ℝ)) * (twists (n+1) Q).card := by
  have hc := (collisions_ordered H.pool hd).trans (overlap_step hh hn H hl)
  rw [twist_card H.pool (n+1),mul_left_comm] at hc
  exact le_of_mul_le_mul_left hc (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem collision_pair {δ : ℝ}
    (hs : ∀ d ∈ D, ((collisions D d).card:ℝ) ≤ δ*D.card) :
    ((overlaps D).card:ℝ) ≤ δ*(D.card:ℝ)^2 := by
  rw [overlaps,card_sigma,Nat.cast_sum]
  exact (sum_le_sum hs).trans_eq (by rw [sum_const,nsmul_eq_mul]; ring)

theorem overlap_window {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (ha : Allowed A) (hne : A.Nonempty) :
    ∀ᶠ h : ℕ in atTop,
      let D := twists (2*h) (window A h)
      0 < D.card ∧
      (∀ d ∈ D, ((collisions D d).card:ℝ) ≤ exp (-77*(h:ℝ))*D.card) ∧
      ((overlaps D).card:ℝ)/(D.card:ℝ)^2 ≤ exp (-77*(h:ℝ)) := by
  filter_upwards [window_statistics ha hne,window_sharp ha hne,
    eventually_ge_atTop (512:ℕ)] with h H hl hh
  generalize he : 2*h = k
  cases k with
  | zero => omega
  | succ n =>
    have hc := fun d hd => collision_fixed hh he.symm.le H hl (d:=d) hd
    have hp := (H.tuples (n+1) he.symm.le).1
    rw [twist_card H.pool] at hp
    have hp' := Nat.cast_pos.mp (pos_of_mul_pos_right hp (Nat.cast_nonneg _))
    exact ⟨hp',hc,(div_le_iff₀ (by positivity)).mpr (collision_pair hc)⟩

#print axioms collision_fixed
#print axioms overlap_window
end
end FourSelmer
