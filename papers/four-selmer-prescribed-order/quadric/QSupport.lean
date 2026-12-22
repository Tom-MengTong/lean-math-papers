import QTrimmed
import Sieve
/-! Count only squarefree divisors, even for arbitrarily large powers
of bad primes. This is where the divisor estimate from the port enters. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Residue
noncomputable section
variable {P : ℕ} {G : Rect}

lemma bad_range (h : G.Size) : 0 < G.bad ∧ G.bad ≤ G.P^9 := by
  have hx : G.bad = 2*G.b.natAbs*G.c.natAbs*G.A.natAbs*G.d.natAbs*G.B.natAbs := by
    simp [Rect.bad,Int.natAbs_mul]
  rw [hx]
  have h₁ := h.rhs
  have h₂ := h.c
  have h₃ := h.a
  have h₄ := h.d
  have h₅ := h.b
  refine ⟨by have := h₁.1; have := h₂.1; have := h₃.1; have := h₄.1; have := h₅.1; positivity,?_⟩
  have hf := h.fit
  calc
    _ ≤ G.P * G.P^4 * G.P * G.P * G.P * G.P := by
      gcongr
      · exact h.big
      · exact h₁.2
      · exact h₂.2.trans hf
      · exact h₃.2.trans hf
      · exact h₄.2.trans hf
      · exact h₅.2.trans hf
    _ = _ := by ring

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

lemma rad_dvd {d n : ℕ} (h : Squarefree d) (hd : d ∣ n) (hn : n ≠ 0) :
    d ∣ rad n := by
  rw [←Nat.prod_primeFactors_of_squarefree h]
  exact prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono hd hn)

lemma small_divisors {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P n : ℕ), n ≤ P^10 → Squarefree n →
      (n.divisors.card:ℝ) ≤ C * (P:ℝ)^(10*ε) := by
  obtain ⟨C,hC,h⟩ := QuadraticLargeSieve.HeathBrownDyadic.Wide.divisor_power he
  refine ⟨C,hC,fun P n hn hs => ?_⟩
  have ht : (n.divisors.card:ℝ) ≤ (n.divisors.card:ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n.divisors.card
  apply (ht.trans (h n hs)).trans
  rw [Real.rpow_mul (by positivity),Real.rpow_ofNat]
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) he.le

def triples (P b : ℕ) := (Icc 1 P).sigma fun t => (rad (t*b)).divisors ×ˢ Icc 1 P
def toTriple (b : ℕ) (l : Farey.Den P) : Σ _ : ℕ, ℕ × ℕ :=
  let w := parts l.val b
  ⟨w.t,w.d,w.g⟩

lemma triple_mem {b : ℕ} (hb : 0 < b) (l : Farey.Den P) :
    toTriple b l ∈ triples P b := by
  let w := parts l.val b
  have hu : w.g*(w.t^2*w.d) ≤ P := w.mul.le.trans (Farey.den_le _)
  have ht : 0 < w.t*b := Nat.mul_pos w.t_pos hb
  refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨w.t_pos,?_⟩,mem_product.mpr ⟨?_,mem_Icc.mpr ⟨w.g_pos,?_⟩⟩⟩
  · exact (Nat.le_self_pow (by decide : 2 ≠ 0) w.t).trans
      ((Nat.le_mul_of_pos_right _ w.d_pos).trans ((Nat.le_mul_of_pos_left _ w.g_pos).trans hu))
  · exact Nat.mem_divisors.mpr ⟨rad_dvd w.sf_d w.dvd ht.ne',
      (Nat.squarefree_prod_primeFactors (w.t*b)).ne_zero⟩
  · exact (Nat.le_mul_of_pos_right _ w.res_pos).trans hu

lemma triple_injective (b : ℕ) : Function.Injective (toTriple (P:=P) b) := by
  let f (x : Σ _ : ℕ, ℕ × ℕ) := x.2.2*(x.1^2*x.2.1)
  have he (l : Farey.Den P) : f (toTriple b l) = l.val := (parts l.val b).mul
  exact fun l k h => Subtype.ext ((he l).symm.trans ((congrArg f h).trans (he k)))

#print axioms small_divisors
end
end FourSelmer.Arc.Residue
