import RMSample
/-! Verification of the changing set of labels and of the coefficient
conditions needed in removing the residue score. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {A X : ℝ} {l k : ℤ} {P B : Finset ℕ} {p h : ℕ}

lemma width_log (a : AffineSample B P l k A X) (hp : p ∈ P) (hx : A ≤ X)
    (hA : 1 ≤ A) : (width l k p:ℝ) ≤ 4*log X := by
  let N := affineValue l k p
  have hX := zero_lt_one.trans_le (hA.trans hx)
  have hN : 2^N.primeFactors.card ≤ N := calc
    _ = ∏ _q ∈ N.primeFactors, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ q ∈ N.primeFactors, q :=
      prod_le_prod₀ (fun _ _ => by omega) (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
    _ = N := Nat.prod_primeFactors_of_squarefree (a.sf p hp)
  have he : (2:ℝ)^width l k p ≤ (N:ℝ) := by exact_mod_cast hN
  have hb := he.trans ((a.cutoffN p hp).trans (mul_le_mul_of_nonneg_right hx hX.le))
  have hd := log_le_log (by positivity) hb
  rw [Real.log_pow,Real.log_mul hX.ne' hX.ne'] at hd
  linarith [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) (width l k p))]

lemma ranges (a : AffineSample B P l k A X) (hx : A ≤ X) (hA : 1 ≤ A) (hX : exp 1 ≤ X) :
    ∃ (N : ℕ) (T : Finset ℕ), P ⊆ range N ∧ (N:ℝ) ≤ (A+5)*X ∧
      X ≤ (A+5)*log X*P.card ∧ (T.card:ℝ) ≤ (A+5)*log X ∧
      ∀ p ∈ P, width l k p ∈ T := by
  have h1 := hA.trans hx
  have hL := log_le_log (exp_pos 1) hX
  rw [log_exp] at hL
  have hp := zero_lt_one.trans_le hA
  have he := zero_lt_one.trans_le h1
  have hl := zero_lt_one.trans_le hL
  refine ⟨⌈A*X⌉₊+1,range (⌊4*log X⌋₊+1),?_,?_,?_,?_,?_⟩
  · exact fun p hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp
      ((a.cutoffP p hi).trans (Nat.le_ceil (A*X)))))
  · push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ A*X by positivity)]
  · refine a.size.trans ?_
    gcongr
    linarith
  · rw [card_range]
    push_cast
    nlinarith [Nat.floor_le (show 0 ≤ 4*log X by positivity)]
  · exact fun p hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (width_log a hi hx hA)))

lemma coefficients [NeZero (8 * ∏ b ∈ B, b)] (u : Supported B l k A X)
    (q : ℕ) (hq : q ∈ window (classes (8 * ∏ b ∈ B, b) B) h) :
    (l:ZMod q) ≠ 0 ∧ (k:ZMod q) ≠ 0 ∧ cutoff h/2 ≤ q := by
  obtain ⟨hp,hy,_,hc⟩ := (mem_primePool _ _ _ _).mp hq
  let _ : Fact q.Prime := ⟨hp⟩
  have c := classes_allowed (M:=8 * ∏ b ∈ B, b) (dvd_mul_right _ _) B
  have hco := u.co ((ZMod.isUnit_iff_coprime q _).mp (c.units _ hc))
  exact ⟨(cast_unit hco.1).ne_zero,(cast_unit hco.2).ne_zero,hy.le⟩

#print axioms width_log
#print axioms ranges
#print axioms coefficients
end FourSelmer.Pick
