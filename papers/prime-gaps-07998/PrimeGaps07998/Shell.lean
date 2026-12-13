import PrimeGaps07998.PrimeBands

/-! Lower bound for the moving shell. The proof remains at finite L.
We subtract a union bound over its excluded prime factors, so no
independence assumption on the shell is implicit. -/
noncomputable section
open Finset
namespace PrimeGaps

theorem scale_mul {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (L : ℝ) :
    scale L (n * p) = scale L n + scale L p := by
  rw [scale, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]
  rfl

theorem shifted_band {L a t : ℝ} (hL : 0 < L) {p : ℕ} (hp : 0 < p) (f : Column) :
    (∑ n ∈ band L a t with p ∣ n, f n) =
    ∑ k ∈ band L (a - scale L p) (t - scale L p), f (k * p) := by
  symm
  refine sum_bij (fun k _ => k * p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk,ha,ht⟩ := (mem_band hL).mp hk
    refine mem_filter.mpr ⟨(mem_band hL).mpr ⟨Nat.mul_pos hk hp, ?_⟩, dvd_mul_left _ _⟩
    rw [scale_mul hk hp]
    exact ⟨by linarith, by linarith⟩
  · exact fun _ _ _ _ he => Nat.mul_right_cancel hp he
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    obtain ⟨hn,ha,ht⟩ := (mem_band hL).mp hn
    have he := Nat.div_mul_cancel hd
    have hj := Nat.div_pos (Nat.le_of_dvd hn hd) hp
    have hm := scale_mul hj hp L
    rw [he] at hm
    exact ⟨n / p, (mem_band hL).mpr ⟨hj, by linarith, by linarith⟩, he⟩

theorem loss_per_prime {L : ℝ} (hL : 0 < L) {p : ℕ}
    (hp : p ∈ primeBand L (17 / 100) H) :
    (∑ n ∈ band L (1 / 5) H with p ∣ n, mass L n) ≤ (δ + 37 / L) * (1 / ((p : ℝ) - 1)) := by
  obtain ⟨hb, hp⟩ := mem_filter.mp hp
  have ht := ((mem_band hL).mp hb).2.2
  have h1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [shifted_band hL hp.pos]
  let B := band L (1 / 5 - scale L p) (H - scale L p)
  calc
    _ ≤ ∑ k ∈ B, mass L k / ((p : ℝ) - 1) := by
      refine sum_le_sum fun k _ => ?_
      by_cases hd : p ∣ k
      · rw [mass_repeat hp hd]
        exact div_nonneg (mass_nonneg hL.le k) (sub_nonneg.mpr h1.le)
      exact (mass_mul_prime hp hd L).le
    _ = (∑ k ∈ B, mass L k) / ((p : ℝ) - 1) := (sum_div _ _ _).symm
    _ ≤ (δ + 37 / L) / ((p : ℝ) - 1) := by
      refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr h1.le)
      have h := mass_band_upper hL (sub_le_sub_right (by norm_num [H] : (1 / 5 : ℝ) ≤ H)
        (scale L p)) (sub_nonneg.mpr ht)
      unfold B δ
      linarith
    _ = _ := by ring

theorem shell_loss {L : ℝ} (hL : 0 < L) :
    (∑ n ∈ band L (1 / 5) H, mass L n) ≤
      (∑ n ∈ shellSet (cutoff L H) L, mass L n) +
        (δ + 37 / L) * primeLoss L (17 / 100) H := by
  let B := band L (1 / 5) H
  let P := primeBand L (17 / 100) H
  let W := shellSet (cutoff L H) L
  have sub : W ⊆ B := by
    intro n hn
    obtain ⟨h1,h2,h3,_⟩ := mem_filter.mp hn
    exact (mem_band hL).mpr ⟨(mem_Icc.mp h1).1, h2,h3⟩
  have cover : ∀ n ∈ B, n ∉ W → ∃ p ∈ P, p ∣ n := by
    intro n hn hw
    obtain ⟨h0,h1,h2⟩ := (mem_band hL).mp hn
    have h3 : ¬∀ p ∈ n.primeFactors, scale L p ≤ 17 / 100 :=
      fun h => hw (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨h0, (le_cutoff hL h0).mpr h2⟩,h1,h2,h⟩)
    push Not at h3
    obtain ⟨p,hp,hg⟩ := h3
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hle := (Nat.le_of_dvd h0 hd).trans ((le_cutoff hL h0).mpr h2)
    exact ⟨p,mem_filter.mpr ⟨(mem_band hL).mpr
      ⟨hp.pos,hg,(le_cutoff hL hp.pos).mp hle⟩,hp⟩,hd⟩
  have h : (∑ n ∈ B, mass L n) ≤ (∑ n ∈ W, mass L n) +
      ∑ p ∈ P, ∑ n ∈ B with p ∣ n, mass L n := by
    have e : (∑ n ∈ W, mass L n) = ∑ n ∈ B, if n ∈ W then mass L n else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
    simp only [e, sum_filter]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hpos : ∀ p ∈ P, (0 : ℝ) ≤ if p ∣ n then mass L n else 0 :=
      fun p _ => by split_ifs <;> simp [mass_nonneg hL.le]
    by_cases hw : n ∈ W
    · rw [ite_eq_left hw]
      exact le_add_of_nonneg_right (sum_nonneg hpos)
    obtain ⟨p,hp,hd⟩ := cover n hn hw
    rw [ite_eq_right hw, zero_add]
    exact le_trans (ite_eq_left (e := (0 : ℝ)) hd).symm.le
      (single_le_sum hpos hp)
  refine h.trans (add_le_add le_rfl ?_)
  rw [primeLoss, mul_sum]
  exact sum_le_sum fun _ hp => loss_per_prime hL hp

theorem shell_mass {L : ℝ} (hL : 10 ^ 9 ≤ L) :
    4 / 5 * δ ≤ ∑ n ∈ shellSet (cutoff L H) L, mass L n := by
  have hL' : 0 < L := by linarith
  have h1 := mass_band_lower hL' (by norm_num [H] : (1 / 5 : ℝ) ≤ H) (by norm_num)
  have h2 := shell_loss hL'
  have h3 := mul_le_mul_of_nonneg_left (primeLoss_shell hL)
    (show (0 : ℝ) ≤ δ + 37 / L from add_nonneg (by norm_num [δ,H]) (by positivity))
  have h4 : 37 / L ≤ 37 / (10 ^ 9) := by gcongr
  unfold δ H at *
  linarith only [h1,h2,h3,h4]

theorem shell_proved {L ε : ℝ} (hL : 10 ^ 9 ≤ L) (hε : 0 ≤ ε) (iE : ℝ) :
    Shell (shellMoments (cutoff L H) L iE) ε :=
  actual_shell _ (by linarith) _ _ ((sub_le_self _ hε).trans (shell_mass hL))

end PrimeGaps
