import PrimeGaps07998.RosserMain
import PrimeGaps07998.OuterReduction

/-! Convert the sieve to a single signed finite remainder on the actual
half-open interval, with its original integer endpoints. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Finset Radical LocalMass Real
variable {n m : ℕ} {P S : Finset ℕ} {X L : ℝ}

def hit (m p : ℕ) : ℝ := if p ∣ m then 1 else 0

theorem hit_unit (m p : ℕ) : hit m p ∈ Set.Icc (0:ℝ) 1 := by
  unfold hit
  split <;> simp

theorem hit_prod (hP : AllPrime P) (m : ℕ) :
    ∏ p ∈ P, hit m p = if value P ∣ m then 1 else 0 := by
  by_cases h : value P ∣ m
  · rw [ite_eq_left h]
    exact prod_eq_one fun p hp => ite_eq_left (dvd_trans (dvd_prod_of_mem (fun p : ℕ => p) hp) h)
  · rw [ite_eq_right h]
    have hh : ∃ p ∈ P, ¬ p ∣ m := by
      by_contra! hh
      have hm : m ≠ 0 := by rintro rfl; exact h (dvd_zero _)
      apply h
      apply dvd_trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) ?_) (Nat.prod_primeFactors_dvd m)
      exact fun p hp => Nat.mem_primeFactors.mpr ⟨hP p hp, hh p hp,hm⟩
    obtain ⟨p,hp,hn⟩ := hh
    exact prod_eq_zero hp (show hit m p = 0 from ite_eq_right hn)

theorem density_prod (P : Finset ℕ) : ∏ p ∈ P, density p = 1/(value P:ℝ) := by
  simp [density,value]

theorem sum_hit (hP : AllPrime P) (S : Finset ℕ) :
    ∑ m ∈ S, (∏ p ∈ P, hit m p) = Upper.mass S (value P) := by
  simp only [hit_prod hP,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Upper.mass]

open scoped Classical in
def support (X : ℝ) (n : ℕ) := (small n).powerset.filter (Good true X)
def error (L : ℝ) :=
  ∑ P ∈ support (scale L) ⌊exp L⌋₊, sign P * Upper.rem (Upper.squareSet L) L (value P)

theorem mem_support : P ∈ support X n ↔ P ⊆ small n ∧ Good true X P := by
  simp [support]

theorem evaluate (L : ℝ) :
    ∑ m ∈ Upper.squareSet L, mass true (scale L) ⌊exp L⌋₊ (hit m) =
      exp L * mass true (scale L) ⌊exp L⌋₊ density + error L := by
  classical
  unfold mass error support
  rw [sum_comm,Finset.mul_sum,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun P hp => ?_
  rw [← Finset.mul_sum,sum_hit ((primes _).sub (mem_powerset.mp hp)),density_prod,coeff,Upper.rem]
  split <;> ring

theorem prime_free (hl : 0 ≤ L) (hm : m ∈ Wings.slice (exp L^2)) :
    free ⌊exp L⌋₊ (hit m) = 1 := by
  obtain ⟨⟨h₁,_⟩,hp⟩ := (Wings.mem_slice (by positivity) m).mp hm
  refine prod_eq_one fun p h => ?_
  obtain ⟨hq,he⟩ := mem_small.mp h
  have hd : ¬ p ∣ m := by
    intro h
    have e := (hp.eq_one_or_self_of_dvd p h).resolve_left hq.ne_one
    rw [e] at he
    exact (not_lt.mpr ((Nat.le_floor_iff (exp_pos _).le).mp he)) <|
      lt_of_le_of_lt (le_self_pow₀ (one_le_exp_iff.mpr hl) (by decide)) h₁
  simp [hit,hd]

theorem window (hl : threshold ≤ L) : ((Wings.slice (exp L^2)).card:ℝ) ≤
    (18/11)*exp L/L + error L := by
  classical
  have h0 : 0 ≤ L := (show (0:ℝ) ≤ 40 by norm_num).trans ((le_max_left _ _).trans hl)
  have hs : Wings.slice (exp L^2) ⊆ Upper.squareSet L :=
    fun _ hm => (mem_filter.mp (Upper.slice_sifted h0 hm)).1
  have hn (m : ℕ) : 0 ≤ free ⌊exp L⌋₊ (hit m) :=
    prod_nonneg fun p _ => sub_nonneg.mpr (hit_unit m p).2
  calc
    _ = ∑ m ∈ Wings.slice (exp L^2), free ⌊exp L⌋₊ (hit m) := by
      rw [sum_congr rfl (fun _ hm => prime_free h0 hm)]
      simp
    _ ≤ ∑ m ∈ Upper.squareSet L, free ⌊exp L⌋₊ (hit m) :=
      sum_le_sum_of_subset_of_nonneg hs fun m _ _ => hn m
    _ ≤ ∑ m ∈ Upper.squareSet L, mass true (scale L) ⌊exp L⌋₊ (hit m) :=
      sum_le_sum fun m _ => (bracket (fun p _ => hit_unit m p) _ _).2
    _ ≤ _ := by
      rw [evaluate]
      exact add_le_add_left ((mul_le_mul_of_nonneg_left (terminal hl) (exp_pos _).le).trans_eq
        (by ring)) _

end PrimeGaps.Rosser
