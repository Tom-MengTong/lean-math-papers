import PACenter

/-! All the size conditions for the first application, including the
odd-part support and the strict interval. -/
open Finset Real Filter
namespace FourSelmer.PrimeSample
noncomputable section
variable {B : Finset ℕ} {c k b v p : ℕ}

lemma Center.factor (K : Center B k) (q : ℕ) (hq : q.Prime) (h : q ∣ k) :
    q ∣ modulus B := by
  by_cases hx : q = 2
  · rw [hx]; exact dvd_trans (by decide : 2 ∣ 8) (dvd_mul_right _ _)
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun r => r) (K.primes q hq hx h)) _

lemma Center.coprime (K : Center B k) (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q)
    (hc : c = 3 ∨ c = 5) (hp : p ∈ center B c k) :
    (modulus B).Coprime (k-p) := by
  obtain ⟨_,_,u,t,_,h⟩ := (center_mem hc).mp hp
  have a : address B c p := ⟨t,h⟩
  have e : p ≤ k := Nat.cast_le (α:=ℝ) |>.mp (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  exact K.cop e (a.unit hc hb)

theorem center_ready (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (hc : c = 3 ∨ c = 5) :
    ∀ᶠ k : ℕ in atTop, Center B k →
      Ready B (center B c k) (-1) k (control B 1) k := by
  let A := control B 1
  have hA : 4 ≤ A := control_large _ _
  filter_upwards [center_size hb hc,eventually_ge_atTop (2:ℕ)] with k e hk
  intro K
  have hr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht : (k:ℝ) ≤ A*k := by nlinarith
  have H (p) (hp : p ∈ center B c k) := (center_mem hc).mp hp
  have u (p) (hp : p ∈ center B c k) : p < k :=
    Nat.cast_lt (α:=ℝ) |>.mp (by linarith [(H p hp).2.2.1])
  refine ⟨⟨by norm_num,e K,fun p hp => (H p hp).1,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,by omega,?_,?_,?_⟩
  · intro p hp
    exact (Nat.cast_le.mpr (u p hp).le).trans ht
  · intro p hp
    rw [neg_one_mul]
    have := u _ hp
    omega
  · intro p hp
    rw [center_value]
    exact (Nat.cast_le.mpr (Nat.sub_le k p)).trans ht
  · intro p hp
    rw [center_value]
    exact (H p hp).2.2.2.2.1
  · intro p hp
    rw [center_value,←Nat.coprime_two_left]
    exact Nat.Coprime.of_dvd_left (dvd_trans (by decide : 2 ∣ 8) (modulus_conditions hb).2.1)
      (K.coprime hb hc hp)
  · intro p hp q hq
    rw [center_value]
    exact (hb q hq).1.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left ((modulus_conditions hb).2.2 q hq).2 (K.coprime hb hc hp))
  · intro p hp
    change (k:ℝ) ≤ A*p
    nlinarith [(H p hp).2.1]
  · intro p hp
    rw [center_value,Nat.cast_sub (u p hp).le]
    change (k:ℝ) ≤ A*(k-p:ℝ)
    nlinarith [(H p hp).2.2.1]
  · change _ ≤ A
    norm_num
    linarith
  · rw [Int.natAbs_natCast]
    exact ht
  · intro q hq d
    apply K.factor q hq
    simpa using d

lemma power_center (hb : Odd b) (hv : 3 ≤ v) : Center b.primeFactors (b*2^v) := by
  refine ⟨?_,?_⟩
  · rw [mul_comm b]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 hv) (Nat.prod_primeFactors_dvd _)
  intro q hq hn hd
  have ne : b ≠ 0 := by intro e; subst b; norm_num at hb
  refine Nat.mem_primeFactors.mpr ⟨hq,?_,ne⟩
  exact (hq.dvd_mul.mp hd).resolve_right fun h => hn (two_power_prime hq h)

lemma powers_increase (hb : Odd b) :
    Tendsto (fun v : ℕ => b*2^v) atTop atTop := by
  have t : Tendsto (fun v : ℕ => (2:ℕ)^v) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have i : 0 < b := by rw [Nat.odd_iff] at hb; omega
  exact tendsto_atTop_mono (fun v => Nat.le_mul_of_pos_left _ i) t

theorem powers_ready (hb : Odd b) (hc : c = 3 ∨ c = 5) :
    ∀ᶠ v : ℕ in atTop, let k := b*2^v
      Ready b.primeFactors (center b.primeFactors c k) (-1) k (control b.primeFactors 1) k := by
  filter_upwards [(powers_increase hb).eventually (center_ready (odd_support hb) hc),
    eventually_ge_atTop (3:ℕ)] with v e hv
  exact e (power_center hb hv)

#print axioms center_ready
#print axioms powers_ready
end
end FourSelmer.PrimeSample
