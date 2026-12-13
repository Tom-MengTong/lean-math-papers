import PrimeGaps07998.Deletion
import PrimeGaps07998.HarmonicFloor

/-!
# Reassembling the logarithm of the lcm

The p-deletion difference is in the order “deleted minus full”.
The minus sign in log(X/lcm) is essential.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset Radical

def piece (K : ℕ) (L : ℝ) (f g : Column) (p q r : ℕ) : ℝ :=
  if p ∈ joint q r then 0 else block K L f g q r

theorem no_zero (q r : ℕ) : 0 ∉ joint q r :=
  fun h => (joint_primes _ _ _ h).ne_zero rfl

theorem term_expansion {K q r : ℕ} (hq : q ∈ ids K) (hr : r ∈ ids K)
    (L X : ℝ) (f g : Column) :
    cf K L f q * cf K L g r * approx X (q.lcm r) =
      (Real.log X + Real.eulerMascheroniConstant) * piece K L f g 0 q r +
        ∑ p ∈ low K, Real.log p * (piece K L f g p q r - piece K L f g 0 q r) := by
  by_cases hs : Squarefree q
  · by_cases ht : Squarefree r
    · have hi : joint q r ⊆ low K := union_subset (base_covers hq) (base_covers hr)
      have he : (∑ p ∈ low K, Real.log p * (piece K L f g p q r - piece K L f g 0 q r)) =
          Real.log (q.lcm r) * (-block K L f g q r) := by
        rw [joint_log hs ht,sum_mul]
        symm
        refine Eq.trans ?_ (sum_subset hi (f := fun p : ℕ =>
          Real.log p * (piece K L f g p q r - piece K L f g 0 q r))
          (by intro p _ hm; simp [piece,hm,no_zero]))
        exact sum_congr rfl fun p hp => by simp [piece,hp,no_zero]
      rw [he,piece,ite_eq_right (no_zero _ _),approx,block]
      ring
    · simp [piece,block,cf_zero ht]
  · simp [piece,block,cf_zero hs]

theorem center_eq_masked (K : ℕ) (L X : ℝ) (f g : Column) :
    center K L X f g = (Real.log X + Real.eulerMascheroniConstant) * masked K L f g 0 +
      ∑ p ∈ low K, Real.log p * (masked K L f g p - masked K L f g 0) := by
  have he : ∀ p, masked K L f g p = ∑ q ∈ ids K, ∑ r ∈ ids K, piece K L f g p q r :=
    fun _ => rfl
  simp only [center,he,← sum_sub_distrib,mul_sum]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun r hr => term_expansion hq hr L X f g

def logDiag (K : ℕ) (L : ℝ) (f g : Column) :=
  ∑ k ∈ ids K, mass L k * f k * g k * Real.log k

theorem log_charged (K : ℕ) (L : ℝ) (f g : Column) :
    ∑ p ∈ low K, Real.log p * charged K L f g p = logDiag K L f g := by
  simp only [charged,sum_filter,mul_sum,logDiag]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  by_cases hs : Squarefree k
  · have hi : (low K).filter (fun p => p ∣ k) = k.primeFactors := by
      ext p
      exact ⟨fun h => Nat.mem_primeFactors.mpr ⟨base_primes _ _ (mem_filter.mp h).1,
        (mem_filter.mp h).2,(Nat.ne_of_gt (mem_Icc.mp hk).1)⟩,
        fun h => mem_filter.mpr ⟨base_covers hk h,(Nat.mem_primeFactors.mp h).2.1⟩⟩
    have hl : Real.log k = ∑ p ∈ k.primeFactors, Real.log p := by
      have hv : value k.primeFactors = k := Nat.prod_primeFactors_of_squarefree hs
      calc
        _ = Real.log (value k.primeFactors) := by rw [hv]
        _ = _ := by
          rw [value,Nat.cast_prod]
          exact Real.log_prod fun _ hp => Nat.cast_ne_zero.mpr
            (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp only [mul_ite,mul_zero]
    rw [← sum_filter,hi,← sum_mul,← hl,mul_comm]
  · simp [absent L hs]

def arcs (K : ℕ) (L : ℝ) (f g : Column) :=
  ∑ p ∈ low K, scale L p * neighbours K L f g p

def repeatCharge (K : ℕ) (L : ℝ) (f g : Column) :=
  ∑ p ∈ low K, Real.log p * (charged K L f g p / ((p:ℝ)-1))

def main (K : ℕ) (L t : ℝ) (f g : Column) :=
  ∑ k ∈ ids K, mass L k * ((t - scale L k) * f k * g k +
    ∑ p ∈ low K, primeWeight L p *
      (f k * liftPrime K p g k + g k * liftPrime K p f k))

theorem main_eq (K : ℕ) (L t : ℝ) (f g : Column) :
    main K L t f g = t * diag K L f g - logDiag K L f g / L + arcs K L f g := by
  simp only [main,diag,logDiag,arcs,neighbours,mul_sum,sum_div]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_add,mul_sum]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun p _ => ?_)
  · unfold scale; ring
  · unfold primeWeight; ring

theorem center_decomposition (K : ℕ) (L t : ℝ) (hl : 0 < L) (f g : Column) :
    center K L (Real.exp (t*L)) f g =
      main K L t f g + (Real.eulerMascheroniConstant * diag K L f g + repeatCharge K L f g)/L := by
  rw [center_eq_masked,Real.log_exp,main_eq,← log_charged,arcs,repeatCharge]
  have hi : ∑ p ∈ low K, Real.log p * (masked K L f g p - masked K L f g 0) =
      ∑ p ∈ low K, (scale L p * neighbours K L f g p +
        Real.log p * (charged K L f g p / ((p:ℝ)-1)) / L - Real.log p * charged K L f g p / L) := by
    refine sum_congr rfl fun p hp => ?_
    rw [mask_difference (base_primes K _ hp),scale]
    ring
  rw [hi,mask_zero,sum_sub_distrib,sum_add_distrib,← sum_div,← sum_div]
  field_simp
  ring

end PrimeGaps.Pair
