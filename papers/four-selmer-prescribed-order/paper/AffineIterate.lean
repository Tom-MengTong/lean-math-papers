import AffineCRT

/-! The complete mean of the sum of the two indicators at each prime
can be compared one factor at a time. -/
open Finset
namespace FourSelmer.Signs
noncomputable section

def ones (b : Bits) := b.1.toNat + b.2.toNat
def toss (f : ℕ → ℂ) (n : ℕ) := (∑ b : Bits, f (n+ones b))/4
def coin (f : ℕ → ℂ) (n : ℕ) := (f n + f (n+1))/2

theorem two_coins (f : ℕ → ℂ) : toss f = coin (coin f) := by
  funext n
  simp [toss,coin,ones,Fintype.sum_prod_type,add_assoc]
  ring

theorem toss_norm {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) (n : ℕ) : ‖toss f n‖ ≤ 1 := by
  have h0 : ‖∑ b : Bits, f (n+ones b)‖ ≤ 4 :=
    (norm_sum_le _ _).trans ((sum_le_sum fun b _ => hf _).trans_eq (by norm_num [Bits]))
  rw [toss,norm_div,show ‖(4:ℂ)‖ = 4 by norm_num,div_le_iff₀ (by norm_num)]
  simpa using h0

def Approximates (m n : ℕ) [NeZero m] (z : ZMod m → ℕ) (δ : ℝ) :=
  ∀ f : ℕ → ℂ, (∀ i, ‖f i‖ ≤ 1) →
    ‖avg m (fun x => f (z x)) - (coin^[2*n] f) 0‖ ≤ δ

theorem empty : Approximates 1 0 (fun _ => 0) 0 := by
  intro f _
  simp [avg]

variable {d q n : ℕ} [NeZero d] [Fact q.Prime] {l k : ZMod q} {δ : ℝ} {z : ZMod d → ℕ}

def extend (hc : q.Coprime d) (l k : ZMod q) (z : ZMod d → ℕ) (x : ZMod (q*d)) :=
  let u := ZMod.chineseRemainder hc x
  z u.2 + ones (read l k u.1)

theorem propagate (hc : q.Coprime d) (ho : q ≠ 2) (hl : l ≠ 0) (hk : k ≠ 0)
    (H : Approximates d n z δ) :
    Approximates (q*d) (n+1) (extend hc l k z) (5/(q:ℝ)+δ) := by
  intro f hf
  have he := step_error hc ho hl hk (fun y b => f (z y + ones b)) (fun _ _ => hf _)
  have hh := H (toss f) (toss_norm hf)
  rw [Nat.mul_succ,Function.iterate_add_apply]
  rw [show coin^[2] f = toss f from (two_coins f).symm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hh)

#print axioms two_coins
#print axioms empty
#print axioms propagate
end
end FourSelmer.Signs
