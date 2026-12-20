module

public import CasselsArithmetic.UpperEntryFormula

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace UpperEntry
open Primes CasselsRelations.Frame Trace
local notation "G" => AbsoluteGaloisGroup ℚ
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

def negative (x : ℤ) : F := if x < 0 then 1 else 0

theorem signed_read {x : ℤ} (n : x ≠ 0) (a : I → F)
    (z : ∀ p : ℕ, p.Prime → parity p x = parity p (Trace.mask o a))
    {v : I → F} {e : F} {σ : G} (h : ∀ i, Mixed.Reads σ (o.p i) (v i))
    (m : Mixed.Reads σ (-1) e) :
    Mixed.Reads σ (x:Closure) (negative x * e + ∑ i, a i * v i) := by
  obtain ⟨t,l⟩ := congruent_square (abs_pos.mpr n) (mask_pos o a)
    (fun p hp => by simpa only [parity,← Int.natCast_natAbs,Int.natAbs_natCast] using z p hp)
  have s : Mixed.Reads σ (|x|:ℤ) (∑ i, a i * v i) := by
    have r := (Mixed.Reads.square (σ := σ) (x := (t:Closure)) (by simp)).div (read_mask a h)
    have u : (Trace.mask o a:Closure) ≠ 0 := by exact_mod_cast (mask_pos o a).ne'
    rw [← Int.cast_pow,← l,Int.cast_mul,mul_div_cancel_right₀ _ u,zero_add] at r
    exact r
  by_cases b : x < 0
  · simpa only [negative,ite_eq_left b,one_mul,abs_of_neg b,Int.cast_neg,neg_mul,neg_neg]
      using m.mul s
  simpa only [negative,ite_eq_right b,zero_mul,zero_add,abs_of_nonneg (le_of_not_gt b)] using s

theorem row_read (d : Row → ℤ) (n : ∀ i, d (b i) ≠ 0)
    (k : ∀ j p, Nat.Prime p → p ∣ (d (b j)).natAbs → ∃ i, o.p i = p)
    {v : I → F} {e : F} {σ : G} (h : ∀ i, Mixed.Reads σ (o.p i) (v i))
    (m : Mixed.Reads σ (-1) e) :
    Mixed.Reads σ (∏ i, (d (b i):Closure))
      (negative (∏ i, d (b i)) * e + ∑ i, (∑ j, parity (o.p i) (d (b j))) * v i) := by
  rw [← Int.cast_prod]
  refine signed_read (Finset.prod_ne_zero_iff.mpr fun i _ => n i) _ ?_ h m
  intro p hp
  rw [Trace.sum _ n]
  by_cases t : ∃ i, o.p i = p
  · obtain ⟨i,rfl⟩ := t
    rw [mask_at]
  rw [mask_out _ _ hp (not_exists.mp t)]
  exact Finset.sum_eq_zero fun i _ => zero_of_coprime hp (hp.coprime_iff_not_dvd.mpr
    (fun a => t (k i p hp a)))

end UpperEntry
end
end CasselsRelations.Arith
