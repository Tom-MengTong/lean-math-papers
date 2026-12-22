import BinomLaw
import NGResult
open Real Finset FourSelmer.Flip FourSelmer.Gaussian FourSelmer.Signs
noncomputable section
namespace FourSelmer.Central

/-- Parity before truncating the rank at zero. -/
def evenPart (t k : ℕ) := if (k+1)%2=t%2 then rho else 0

lemma expand (t k : ℕ) :
    evenPart t k = rho/2 - (rho/2*(-1)^t)*(-1)^k := by
  unfold evenPart
  rcases Nat.even_or_odd t with ht|ht <;> rcases Nat.even_or_odd k with hk|hk <;>
    rw [ht.neg_one_pow,hk.neg_one_pow] <;>
    simp only [Nat.even_iff,Nat.odd_iff] at ht hk <;> split <;> first | omega | ring

lemma signs_cancel {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ range (n+1), prob n k * (-1)^k = 0 := by
  have e := add_pow (-1:ℝ) 1 n
  rw [neg_add_cancel,zero_pow hn.ne'] at e
  calc
    _ = (∑ k ∈ range (n+1), (-1:ℝ)^k*1^(n-k)*n.choose k)/2^n := by
      rw [sum_div]
      refine sum_congr rfl (fun k _ => ?_)
      rw [one_pow,prob];ring
    _ = 0 := by rw [←e,zero_div]

lemma fair {n : ℕ} (hn : 0 < n) (t : ℕ) :
    ∑ k ∈ range (n+1), prob n k * evenPart t k = rho/2 := by
  simp only [expand,mul_sub,show ∀ k, prob n k * (rho / 2 * (-1) ^ t * (-1) ^ k) =
    (rho/2*(-1)^t) * (prob n k * (-1)^k) by intro k;ring]
  rw [sum_sub_distrib,←sum_mul,←mul_sum,pmass,signs_cancel hn]
  ring

lemma zeroLaw (r : ℕ) : (law r 0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  have q : law r 0 ≤ 1 := (single_le_sum
    (fun j _ => law_nonneg r j) (mem_range.mpr (Nat.succ_pos r))).trans_eq
      (Flip.mass r (r+1) (Nat.lt_succ_self r))
  exact ⟨by exact_mod_cast law_nonneg r 0,by exact_mod_cast q⟩

lemma zero_compare (r : ℕ) :
    |(law r 0:ℝ) - (if r%2=0 then rho else 0)| ≤ 4/3*((2:ℝ)⁻¹)^r := by
  have g : 2*mu 0 = rho := by simp [mu,D];ring
  simpa only [Finset.sum_range_one,parityLaw, Nat.zero_mod,eq_comm (a:=(0:ℕ)),g] using limit_range r 1

#print axioms fair
#print axioms zero_compare
end FourSelmer.Central
