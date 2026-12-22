import ConicInterval

/-! Orthogonality across different periods in §8. Only the first
factor needs to have mean zero on a complete period. -/
open Finset
open scoped ComplexConjugate
namespace FourSelmer.Period
noncomputable section
variable {d e : ℕ} [NeZero d] [NeZero e]

def correlation (F : ZMod d → ℂ) (G : ZMod e → ℂ) (a N : ℕ) :=
  ∑ i ∈ range N, F ((a+i:ℕ):ZMod d) * conj (G ((a+i:ℕ):ZMod e))

theorem complete (hc : d.Coprime e) (F : ZMod d → ℂ) (G : ZMod e → ℂ)
    (hf : (∑ x, F x)=0) (a : ℕ) :
    correlation F G a (d*e) = 0 := by
  let f := fun z : ZMod d × ZMod e => F z.1 * conj (G z.2)
  have hz : (∑ z, f z) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [f,← mul_sum,← sum_mul,hf,zero_mul]
  let M := d*e
  have he (i : Fin M) : ZMod.finEquiv M i = (i.val : ZMod M) := by
    have hu (n : ℕ) [NeZero n] (j : Fin n) : ZMod.finEquiv n j = (j.val : ZMod n) := by
      cases n with
      | zero => exact Fin.elim0 j
      | succ n => exact (ZMod.natCast_zmod_val (n:=n+1) (j : ZMod (n+1))).symm
    exact hu _ _
  let u := (ZMod.finEquiv M).toEquiv.trans
    ((Equiv.addLeft (a:ZMod M)).trans (ZMod.chineseRemainder hc).toEquiv)
  unfold correlation
  rw [← Fin.sum_univ_eq_sum_range,← hz]
  refine Fintype.sum_equiv u _ _ ?_
  intro i
  change F ((a+i.val:ℕ):ZMod d) * conj (G ((a+i.val:ℕ):ZMod e)) =
    f (ZMod.chineseRemainder hc ((a:ZMod M)+ZMod.finEquiv M i))
  rw [he,← Nat.cast_add,map_natCast]
  rfl

omit [NeZero d] [NeZero e] in
theorem trivial_bound (F : ZMod d → ℂ) (G : ZMod e → ℂ)
    {B : ℝ} (hf : ∀ x, ‖F x‖ ≤ B) (hg : ∀ y, ‖G y‖ ≤ B) (a N : ℕ) :
    ‖correlation F G a N‖ ≤ (N:ℝ) * B^2 := by
  have h0 := (norm_nonneg _).trans (hf 0)
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ : ℕ => B^2) ?_).trans_eq (by simp)
  intro i _
  rw [norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) h0

theorem partial_bound (hc : d.Coprime e) (F : ZMod d → ℂ) (G : ZMod e → ℂ)
    (hz : (∑ x, F x)=0) {B : ℝ} (hf : ∀ x, ‖F x‖ ≤ B) (hg : ∀ y, ‖G y‖ ≤ B)
    (a N : ℕ) : ‖correlation F G a N‖ ≤ (d:ℝ)*e*B^2 := by
  have hadd (U V : ℕ) : correlation F G a (U+V) =
      correlation F G a U + correlation F G (a+U) V := by
    unfold correlation
    rw [sum_range_add]
    simp only [add_assoc]
  have hall (k : ℕ) : correlation F G a (d*e*k) = 0 := by
    induction k with
    | zero => simp [correlation]
    | succ k ih => rw [Nat.mul_succ,hadd,ih,complete hc F G hz,add_zero]
  have he : d*e*(N/(d*e)) + N%(d*e) = N := Nat.div_add_mod _ _
  conv_lhs => rw [← he,hadd,hall,zero_add]
  exact (trivial_bound F G hf hg _ _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.mod_lt N (NeZero.pos (d*e))).le) (sq_nonneg _))

#print axioms complete
#print axioms partial_bound
end
end FourSelmer.Period
