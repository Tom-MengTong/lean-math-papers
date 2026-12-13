import PrimeGaps07998.ShellSizes

/-! Multiplicativity on disjoint supports and the exact divisor weight, including the squarefree cut. The singleton mass bound controls both weights separately. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open scoped ArithmeticFunction.Moebius
variable {L c C y z : ℝ} {r s a b q n m l : ℕ}

open scoped Classical

def tagWeight (L : ℝ) (q : ℕ) := L*(mass L q*(μ q:ℝ)*q)
def Clean (L : ℝ) (l q : ℕ) := Squarefree q ∧ light L q ∧ q.Coprime l

theorem mass_join (hl : 0 < L) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    mass L (a*b) = mass L a * mass L b * L := by
  simp only [mass,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
    Int.cast_mul,Nat.totient_mul hc,Nat.cast_mul]
  have h₁ : 0 < (a.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha)
  have h₂ : 0 < (b.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hb)
  field_simp

theorem weight_join (hl : 0 < L) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    tagWeight L (a*b) = tagWeight L a * tagWeight L b := by
  rw [tagWeight,mass_join hl ha hb hc,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,Int.cast_mul,Nat.cast_mul]
  unfold tagWeight
  ring

theorem weight_le (h : Ready L c C) (hr : r ∈ Icc 1 (axis L)) : |tagWeight L r| ≤ HB.B L := by
  have hk := coeff_le_two (singleton_subset_iff.mpr hr)
    (show 100 ≤ L by linarith [h.larg])
    (Pair.cutoff_log h.lp (by norm_num : (0:ℝ) ≤ 17/100) (by norm_num))
    (f:=fun _ => 1) (by simp) r
  have he : r ∈ r.divisors := Nat.mem_divisors.mpr
    ⟨dvd_refl _,Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hr).1⟩
  simp only [coeff,sum_singleton,he,↓reduceIte,mul_one] at hk
  unfold tagWeight
  rw [abs_mul,abs_of_pos h.lp]
  exact (mul_le_mul_of_nonneg_left hk h.lp.le).trans ((mul_comm ..).trans_le h.logroom)

theorem clean_mul (hr : 0 < r) (hs : 0 < s) (hc : r.Coprime s) :
    Clean L l (r*s) ↔ Clean L l r ∧ Clean L l s := by
  rw [Clean,Nat.squarefree_mul hc,light_mul hr hs,Nat.coprime_mul_iff_left]
  unfold Clean
  tauto

theorem pick_weight (hl : 0 < L) (hq : 0 < q) (ho : 0 < l) :
    (if q*l ∈ shellSet (ceiling L) L then mass L (q*l)*(μ q:ℝ)*q else 0) =
      (if light L l then mass L l else 0) *
      (if Clean L l q ∧ q*l ∈ Ioc (ground L) (ceiling L) then tagWeight L q else 0) := by
  simp only [in_shell hl (Nat.mul_pos hq ho),light_mul hq ho]
  by_cases hu : Squarefree (q*l)
  · have hc := Nat.coprime_of_squarefree_mul hu
    have hs := (Nat.squarefree_mul hc).mp hu
    rw [mass_join hl hq ho hc]
    simp only [Clean,hs.1,true_and,tagWeight]
    split_ifs <;> first | tauto | ring
  have hz : mass L (q*l) = 0 := by
    simp [mass,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hu]
  rw [hz]
  by_cases hu' : Squarefree l
  · have he : ¬Clean L l q := fun h => hu ((Nat.squarefree_mul h.2.2).mpr ⟨h.1,hu'⟩)
    simp [he]
  simp [mass,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hu']

end PrimeGaps.HB
