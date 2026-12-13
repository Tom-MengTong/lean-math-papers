import PrimeGaps07998.Mass

/-!
# A uniform explicit error for the actual Selberg mass

No unspecified limiting constant is needed. We prove
  harmonic N ≤ Σ_{k≤N} μ²(k)/φ(k) ≤ harmonic N + 36.
The number 36 is chosen for convenience. In the induction on a finite
set of primes, leaving out the composite 4 suffices for the contraction.
-/
noncomputable section
open Finset
open scoped ArithmeticFunction.Moebius
namespace PrimeGaps
namespace LocalMass

def charge (p : ℕ) : ℝ := (37 + Real.log p) / ((p : ℝ) * (p - 1))
private def potential (n : ℕ) : ℝ := (39 + Real.log n) / n

private theorem charge_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ charge p := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp
  exact div_nonneg (add_nonneg (by norm_num) (Real.log_natCast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.le))

private theorem charge_le {p : ℕ} (hp : 2 ≤ p) :
    charge p ≤ potential (p - 1) - potential p := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp
  have h' := sub_pos.mpr h
  have hl := Real.log_le_sub_one_of_pos (div_pos (zero_lt_one.trans h) h')
  rw [Real.log_div (by positivity) h'.ne', le_sub_iff_add_le,
      le_div_iff₀ h'] at hl
  unfold charge potential
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have ha : 0 < (p : ℝ) := by positivity
  field_simp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hdiff : Real.log p - Real.log ((p : ℝ) - 1) ≤ 1 := by
    apply (mul_le_mul_iff_left₀ h').mp
    linarith only [hl, h2]
  linarith only [hl, hdiff]

private theorem all_charges {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ Icc 2 N, charge p ≤ 39 := by
  suffices (∑ p ∈ Icc 2 N, charge p) + potential N ≤ 39 by
    have h : 0 ≤ potential N :=
      div_nonneg (add_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (by positivity)
    linarith
  induction N, hN using Nat.le_induction with
  | base => norm_num [potential]
  | succ m hm hi =>
    rw [sum_Icc_succ_top (by omega : 2 ≤ m + 1)]
    have hb := charge_le (by omega : 2 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hb
    linarith

theorem charge_sum {P : Finset ℕ} (hp : AllPrime P) : ∑ p ∈ P, charge p ≤ 36 := by
  let N := max 4 (P.sup id)
  have hsub : insert 4 P ⊆ Icc 2 N := by
    intro p h
    rw [mem_Icc]
    rcases mem_insert.mp h with rfl | h
    · exact ⟨by norm_num, le_max_left _ _⟩
    exact ⟨(hp p h).two_le, le_trans (le_sup (f := id) h) (le_max_right _ _)⟩
  have h := (sum_le_sum_of_subset_of_nonneg hsub
    (f := charge) (fun p h _ => charge_nonneg (mem_Icc.mp h).1)).trans
      (all_charges (show 1 ≤ N from le_trans (by norm_num : 1 ≤ 4) (le_max_left _ _)))
  have h4 : 4 ∉ P := fun h4 => (by decide : ¬ Nat.Prime 4) (hp _ h4)
  rw [sum_insert h4] at h
  have h4' : 3 ≤ charge 4 := by
    unfold charge
    norm_num
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  linarith

theorem harmonic_window (N : ℕ) {p : ℕ} (hp : p.Prime) :
    (harmonic N : ℝ) - harmonic (N / p) ≤ 1 + Real.log p := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases hN : N = 0
  · simp only [hN, Nat.zero_div, sub_self]
    exact add_nonneg zero_le_one (Real.log_natCast_nonneg _)
  have aux : (N : ℝ) ≤ ((N / p : ℕ) + 1 : ℝ) * p := by
    exact_mod_cast (show N ≤ (N / p + 1) * p by
      rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add hp.pos).le)
  have hl := Real.log_le_log (show (0 : ℝ) < N by positivity) aux
  rw [Real.log_mul (by positivity) h.ne'] at hl
  have hh := log_add_one_le_harmonic (N / p)
  push_cast at hh
  linarith [harmonic_le_one_add_log N]

theorem mass_bounds {P : Finset ℕ} (hP : AllPrime P) (N : ℕ) :
    (harmonic N : ℝ) ≤ total P N ∧ total P N ≤ harmonic N + ∑ p ∈ P, charge p := by
  induction P using Finset.induction_on generalizing N with
  | empty =>
    simp [total, weight, harmonic_eq_sum_Icc]
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hQ := hP.sub (subset_insert p P)
    have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpos : 0 < (p : ℝ) * (p - 1) := mul_pos (zero_lt_one.trans h) (sub_pos.mpr h)
    have hmono : total P (N / p / p) ≤ total P (N / p) :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _))
        fun k _ _ => weight_nonneg hQ k
    have he := install hQ hp hn N
    have hu : total P (N / p) - total P (N / p / p) ≤ 37 + Real.log p := by
      linarith only [(ih hQ (N / p)).2, (ih hQ (N / p / p)).1, charge_sum hQ,
        harmonic_window (N / p) hp]
    constructor
    · exact (ih hQ N).1.trans (sub_nonneg.mp (he.symm ▸
        div_nonneg (sub_nonneg.mpr hmono) hpos.le))
    · rw [sum_insert hn]
      have hi : total (insert p P) N - total P N ≤ charge p :=
        he.le.trans (div_le_div_of_nonneg_right hu hpos.le)
      linarith only [hi, (ih hQ N).2]

end LocalMass

def unscaled (n : ℕ) : ℝ := (μ n : ℝ) ^ 2 / n.totient

theorem unscaled_bounds (N : ℕ) :
    (harmonic N : ℝ) ≤ ∑ n ∈ Icc 1 N, unscaled n ∧
      ∑ n ∈ Icc 1 N, unscaled n ≤ harmonic N + 36 := by
  let P := (Icc 1 N).filter Nat.Prime
  have hp : LocalMass.AllPrime P := fun _ hm => (mem_filter.mp hm).2
  have he : (∑ n ∈ Icc 1 N, unscaled n) = LocalMass.total P N := by
    refine sum_congr rfl fun n hn => ?_
    refine (LocalMass.weight_all hp (mem_Icc.mp hn).1 ?_).symm
    intro p h
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.one_le,
      (Nat.le_of_dvd (mem_Icc.mp hn).1 hd).trans (mem_Icc.mp hn).2⟩, h⟩
  rw [he]
  obtain ⟨lo, hi⟩ := LocalMass.mass_bounds hp N
  exact ⟨lo, hi.trans (by gcongr; exact LocalMass.charge_sum hp)⟩

end PrimeGaps
