import QMesh
/-! The detector annihilates every nonzero frequency of size < M.
No information about the solution set enters the grid weights. -/
open Finset
namespace FourSelmer.Arc.Farey
noncomputable section
variable {P M : ℕ}
lemma E_one {x : ℝ} : E x = 1 ↔ ∃ n : ℤ, x = n := by
  constructor
  · intro he
    have h := E_min x
    rw [he,sub_self,norm_zero] at h
    exact ⟨round x,sub_eq_zero.mp (show remZ x = 0 by
      apply abs_eq_zero.mp; linarith [abs_nonneg (remZ x)])⟩
  · rintro ⟨k,rfl⟩
    exact E_int k

lemma Grid.kill (g : Grid P M) (n : ℤ) (hne : n ≠ 0) (hn : n.natAbs < M) :
    sweep P M (fun t => E (n*t)) = 0 := by
  apply (mul_eq_zero.mp (g.telescope n)).resolve_left
  intro he
  obtain ⟨k,hk⟩ := E_one.mp (sub_eq_zero.mp he)
  rw [div_eq_iff (Nat.cast_ne_zero.mpr g.hm.ne'),mul_comm] at hk
  have hd : (M:ℤ) ∣ n := ⟨k,by exact_mod_cast hk⟩
  exact hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa))

def size (P M : ℕ) : ℕ := ∑ x : Center P, (upper M x + lower M x)
lemma sweep_one (P M : ℕ) : sweep P M (fun _ => 1) = (size P M : ℂ) := by
  simp [sweep,size]

lemma Grid.detect (g : Grid P M) (n : ℤ) (hn : n.natAbs < M) :
    sweep P M (fun t => E (n*t)) = if n = 0 then (size P M:ℂ) else 0 := by
  split_ifs with he
  · subst n; simpa only [Int.cast_zero,zero_mul,E_zero] using sweep_one P M
  exact g.kill n he hn

lemma E_pow (k : ℕ) (x : ℝ) : E (k * x) = E x ^ k := by
  induction k with
  | zero => simp
  | succ i h => rw [Nat.cast_succ,add_mul,one_mul,E_add,h,pow_succ]

def moments (M : ℕ) (x : ℝ) := ∑ n ∈ range M, E (n*x)

lemma moments_re (x : ℝ) (ht : E (M*x) = 1) :
    (moments M x).re = if E x = 1 then (M:ℝ) else 0 := by
  simp only [moments,E_pow] at *
  split_ifs with hh
  · simp [hh]
  have h : (∑ n ∈ range M, E x ^ n) * (E x - 1) = 0 := by
    rw [geom_sum_mul,ht,sub_self]
  rw [(mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hh),Complex.zero_re]

lemma Grid.moments (g : Grid P M) :
    sweep P M (moments M) = (size P M:ℂ) := by
  trans ∑ n ∈ range M, sweep P M (fun t => E (n*t))
  · simp only [sweep,Farey.moments]
    rw [sum_comm (s:=range M)]
    apply sum_congr rfl
    intro x _
    rw [sum_add_distrib,sum_comm (s:=range (upper M x)),sum_comm (s:=range (lower M x))]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr g.hm)]
  · simpa only [Nat.cast_zero,zero_mul,E_zero] using sweep_one P M
  intro n hn hne
  simpa using g.kill (n:ℤ) (by exact_mod_cast hne) (by simpa using mem_range.mp hn)

#print axioms Grid.detect
#print axioms Grid.moments
end
end FourSelmer.Arc.Farey
