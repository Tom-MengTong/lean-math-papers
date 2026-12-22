import AffineFair
import Mathlib.Data.ZMod.Basic

/-! Tensor one local comparison with an arbitrary existing period.
The old period need not itself be prime. -/
open Finset
namespace FourSelmer.Signs
noncomputable section
variable {d q : ℕ} [NeZero d] [Fact q.Prime] {l k : ZMod q}

def avg (m : ℕ) [NeZero m] (f : ZMod m → ℂ) := (∑ x, f x) / (m:ℂ)

def attach (hc : q.Coprime d) (l k : ZMod q) (F : ZMod d → Bits → ℂ) (x : ZMod (q*d)) :=
  let z := ZMod.chineseRemainder hc x
  F z.2 (read l k z.1)

theorem avg_shift {f g : ZMod d → ℂ} {E : ℝ} (hf : ∀ x, ‖f x - g x‖ ≤ E) :
    ‖avg d f - avg d g‖ ≤ E := by
  have h0 : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [avg,avg,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ h0]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum (fun x _ => hf x)).trans_eq
    (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm])

theorem avg_crt (hc : q.Coprime d) (l k : ZMod q) (F : ZMod d → Bits → ℂ) :
    avg (q*d) (attach hc l k F) =
      avg d (fun y => avg q (fun z => F y (read l k z))) := by
  have he : (∑ x, attach hc l k F x) =
      ∑ z : ZMod q × ZMod d, F z.2 (read l k z.1) :=
    Fintype.sum_equiv (ZMod.chineseRemainder hc).toEquiv _ _ (fun _ => rfl)
  unfold avg
  rw [he,Fintype.sum_prod_type,sum_comm,Nat.cast_mul,div_mul_eq_div_div]
  simp only [div_eq_mul_inv,← sum_mul]

theorem step_error (hc : q.Coprime d) (ho : q ≠ 2) (hl : l ≠ 0) (hk : k ≠ 0)
    (F : ZMod d → Bits → ℂ) (hf : ∀ y b, ‖F y b‖ ≤ 1) :
    ‖avg (q*d) (attach hc l k F) - avg d (fun y => (∑ b, F y b)/4)‖ ≤ 5/(q:ℝ) := by
  rw [avg_crt]
  refine avg_shift fun y => ?_
  have hz : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  simpa only [avg,ZMod.card] using local_fair hz hl hk (F y) (hf y)

#print axioms avg_crt
#print axioms step_error
end
end FourSelmer.Signs
