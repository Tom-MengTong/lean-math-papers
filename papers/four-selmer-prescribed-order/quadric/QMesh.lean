import QEndpoint
/-! A finite mesh with integral lengths on every half-arc. Right
halves include the center. Left halves include the initial endpoint. -/
open Finset
namespace FourSelmer.Arc.Farey
noncomputable section
variable {P M : ℕ}
structure Grid (P M : ℕ) : Prop where
  hp : 0 < P
  hm : 0 < M
  dvd : ∀ (l : Den P) (a : (ZMod l.val)ˣ), width l a ∣ M

lemma mesh_exists (hP : 0 < P) (bound : ℕ) :
    ∃ N : ℕ, 0 < N ∧ bound < N * P^2 ∧ Grid P (N * P^2) := by
  let N := (2*P).factorial^2 * (bound+1)
  have ha := Nat.factorial_pos (2*P)
  have hn : 0 < N := by unfold N; positivity
  have hm : 0 < N*P^2 := by positivity
  refine ⟨N,hn,?_,hP,hm,?_⟩
  · exact Nat.lt_of_succ_le (Nat.le_of_dvd hm (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  intro l a
  refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
  rw [width,sq]
  have h := den_le l
  apply Nat.mul_dvd_mul (Nat.dvd_factorial (den_pos l) (by omega))
  have ht := den_le (step l a)
  exact Nat.dvd_factorial (Nat.add_pos_left (den_pos l) _) (by omega)

lemma Grid.edge (g : Grid P M) (l : Den P) (a : (ZMod l.val)ˣ) :
    ((M / width l a:ℕ):ℝ) / M = 1 / (width l a : ℝ) := by
  have hm : (0:ℝ) < M := by exact_mod_cast g.hm
  have ht : (0:ℝ) < width l a := by exact_mod_cast width_pos l a
  rw [div_eq_div_iff hm.ne' ht.ne',one_mul]
  exact_mod_cast Nat.div_mul_cancel (g.dvd l a)

def lower (M : ℕ) (x : Center P) := M / width x.1 (-x.2)
def upper (M : ℕ) (x : Center P) := M / width x.1 x.2

def sweep (P M : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ x : Center P,
    ((∑ j ∈ range (upper M x), f (middle x + (j:ℝ)/M)) +
     (∑ j ∈ range (lower M x), f (middle x - (j+1:ℝ)/M)))

lemma forward (n : ℤ) (t : ℝ) (h m : ℕ) :
    (E (n/(m:ℝ))-1) * (∑ j ∈ range h, E (n * (t + (j:ℝ)/m))) =
      E (n * (t + (h:ℝ)/m)) - E (n * t) := by
  rw [mul_sum]
  let f (j : ℕ) := E (n * (t + (j:ℝ)/m))
  trans ∑ j ∈ range h, (f (j+1) - f j)
  · apply sum_congr rfl
    intro j _
    rw [sub_mul,one_mul,←E_add]
    simp only [f,Nat.cast_add,Nat.cast_one]
    congr 2; ring
  rw [sum_range_sub]
  simp [f]

lemma backward (n : ℤ) (t : ℝ) (h m : ℕ) :
    (E (n/(m:ℝ))-1) * (∑ j ∈ range h, E (n * (t - (j+1:ℝ)/m))) =
      E (n * t) - E (n * (t - (h:ℝ)/m)) := by
  rw [mul_sum]
  let f (j : ℕ) := E (n * (t - (j:ℝ)/m))
  trans ∑ j ∈ range h, (f j - f (j+1))
  · apply sum_congr rfl
    intro j _
    rw [sub_mul,one_mul,←E_add]
    simp only [f,Nat.cast_add,Nat.cast_one]
    congr 2; ring
  rw [sum_range_sub']
  simp [f]

lemma Grid.telescope (g : Grid P M) (n : ℤ) :
    (E (n/(M:ℝ))-1) * sweep P M (fun t => E (n*t)) = 0 := by
  unfold sweep
  rw [mul_sum]
  trans ∑ x : Center P, (E (n * start (neighbor P x)) - E (n * start x))
  · apply sum_congr rfl
    intro x _
    rw [mul_add, forward, backward, upper, lower, g.edge, g.edge, ←endpoints]
    unfold start finish
    ring
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr ((neighbor P).sum_comp (fun x => E (n * start x)))

#print axioms Grid.telescope
end
end FourSelmer.Arc.Farey
