import QSupport
/-! Average the loss at the nonsquarefree and bad part. Inject the
denominators into triples (t,d,g) and sum 1/(tg) over a larger set. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Residue
noncomputable section
variable {P : ℕ} {G : Rect} {B : ℝ}

lemma harm (P : ℕ) : ∑ t ∈ Icc 1 P, (t:ℝ)⁻¹ = har P := by
  symm
  unfold har
  refine sum_bij' (fun i _ => i+1) (fun t _ => t-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at hi; exact mem_Icc.mpr (by omega)
  · intro t ht; simp only [mem_Icc] at ht; exact mem_range.mpr (by omega)
  · intro i _; omega
  · intro t ht; simp only [mem_Icc] at ht; omega
  · intro i _; simp

def weight (x : Σ _ : ℕ, ℕ × ℕ) : ℝ := (x.1:ℝ)⁻¹ * (x.2.2:ℝ)⁻¹
lemma weight_nn (x : Σ _ : ℕ, ℕ × ℕ) : 0 ≤ weight x := by unfold weight; positivity

def cap (P : ℕ) (B : ℝ) := ∀ n : ℕ, n ≤ P^10 → Squarefree n → (n.divisors.card:ℝ) ≤ B

lemma divisor_cap (h : G.Size) (hc : cap G.P B) (t : ℕ) (ht : t ∈ Icc 1 G.P) :
    ((rad (t*G.bad)).divisors.card:ℝ) ≤ B := by
  obtain ⟨hb,hb'⟩ := bad_range h
  obtain ⟨ht,ht'⟩ := mem_Icc.mp ht
  refine hc _ ((Nat.le_of_dvd (Nat.mul_pos ht hb) (t*G.bad).prod_primeFactors_dvd).trans ?_)
    (Nat.squarefree_prod_primeFactors _)
  rw [show G.P^10=G.P*G.P^9 by ring]
  exact Nat.mul_le_mul ht' hb'

lemma sum_triple (h : G.Size) (hc : cap G.P B) :
    ∑ x ∈ triples G.P G.bad, weight x ≤ B * (har G.P)^2 := by
  rw [triples,sum_sigma]
  calc
    _ ≤ ∑ t ∈ Icc 1 G.P, B * ((t:ℝ)⁻¹ * har G.P) := by
      refine sum_le_sum fun t ht => ?_
      rw [sum_product]
      simp only [weight,←mul_sum,harm,sum_const,nsmul_eq_mul]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right (divisor_cap h hc _ ht)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (har_pos _))
    _ = _ := by rw [←mul_sum,←sum_mul,harm,sq]

lemma average_weight (h : G.Size) (hc : cap G.P B) :
    ∑ l : Farey.Den G.P, weight (toTriple G.bad l) ≤ B * (har G.P)^2 := by
  apply le_trans _ (sum_triple h hc)
  rw [←sum_image (triple_injective G.bad).injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨l,_,rfl⟩ := mem_image.mp hz
    exact triple_mem (bad_range h).1 _
  · exact fun x _ _ => weight_nn x

lemma charge (l : Farey.Den P) (b : ℕ) (hc : cap P B) :
    rate l.val b ≤ B * √P * weight (toTriple b l) := by
  let p := parts l.val b
  have hg := p.g_pos
  have ht := p.t_pos
  have he : p.g * p.t^2 ≤ P := by
    apply le_trans _ (p.mul.le.trans (Farey.den_le l))
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ p.d_pos)
  have hup : p.g ≤ P^10 :=
    (Nat.le_mul_of_pos_right _ (pow_pos ht 2)).trans
      (he.trans (Nat.le_self_pow (by decide : 10 ≠ 0) _))
  have hc' := hc p.g hup p.good
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans hc'
  have hgt : (p.g:ℝ) * (p.t:ℝ)^2 ≤ P := by exact_mod_cast he
  have hx := Real.sqrt_le_sqrt hgt
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at hx
  change (p.g.divisors.card:ℝ) / √p.g ≤ B * √P * ((p.t:ℝ)⁻¹ * (p.g:ℝ)⁻¹)
  apply (div_le_div_of_nonneg_right hc' (sqrt_nonneg _)).trans
  calc
    _ = B * (√p.g * p.t) * ((p.t:ℝ)⁻¹ * (p.g:ℝ)⁻¹) := by
      have hg' : (0:ℝ) < p.g := by exact_mod_cast hg
      field_simp
      rw [Real.sq_sqrt hg'.le]
    _ ≤ _ := by gcongr

theorem rate_sum (h : G.Size) (hc : cap G.P B) (hB : 0 ≤ B) :
    ∑ l : Farey.Den G.P, rate l.val G.bad ≤ B^2 * √G.P * L G.P ^ 2 := by
  have hp : 0 < G.P := (by have := h.big; omega)
  refine (sum_le_sum (fun l _ => charge l G.bad hc)).trans ?_
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (average_weight h hc) (by positivity)).trans
  calc
    _ = B^2 * √G.P * har G.P ^ 2 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (har_pos _) (har_L (by omega) hp) _

#print axioms rate_sum
end
end FourSelmer.Arc.Residue
