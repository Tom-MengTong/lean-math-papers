import RMLoss
import ResidueMass
/-! Complete periods for arbitrary nonidentical local weights. -/
open Finset
namespace FourSelmer.Diag
noncomputable section
variable {S : Finset ℕ} {a d : ℕ}

lemma pair_crt [NeZero a] [NeZero d] (hc : a.Coprime d)
    (f : ZMod a → ℝ) (g : ℕ → ℝ) :
    (∑ i ∈ range (a*d), f i * g (i%d)) =
        (∑ i ∈ range a, f i) * ∑ i ∈ range d, g i := by
  let F := fun z : ZMod a × ZMod d => f z.1 * g z.2.val
  have hr := zrange (fun x => F (ZMod.chineseRemainder hc x))
  have hs : ∑ x, F (ZMod.chineseRemainder hc x) = ∑ z, F z :=
    (ZMod.chineseRemainder hc).toEquiv.sum_comp F
  have hg : (∑ i ∈ range d, g i) = ∑ i : ZMod d, g i.val := by
    rw [←zrange]
    exact sum_congr rfl fun i hi => by rw [ZMod.val_natCast_of_lt (mem_range.mp hi)]
  rw [hg,zrange f]
  refine Eq.trans ?_ ((hr.trans hs).trans ?_)
  · exact sum_congr rfl fun i _ => by simp only [F,map_natCast,Prod.fst_natCast,Prod.snd_natCast,
      ZMod.val_natCast]
  rw [Fintype.sum_prod_type,sum_mul]
  exact sum_congr rfl fun x _ => by rw [mul_sum]

lemma periodic (W : ∀ q : ℕ, ZMod q → ℝ) (S : Finset ℕ) (i : ℕ) :
    ∏ q ∈ S, W q ((i%modulus S:ℕ):ZMod q) = ∏ q ∈ S, W q i := by
  refine prod_congr rfl fun q hq => ?_
  have hd : q ∣ modulus S := dvd_prod_of_mem (fun a => a) hq
  have hm := congrArg (fun k : ℕ => (k:ZMod q)) (Nat.mod_mod_of_dvd i hd)
  simpa using congrArg (W q) hm

theorem complete (W : ∀ q : ℕ, ZMod q → ℝ) (hs : ∀ q ∈ S, q.Prime) :
    (∑ i ∈ range (modulus S), ∏ q ∈ S, W q i) =
    ∏ q ∈ S, ∑ i ∈ range q, W q i := by
  induction S using Finset.induction_on with
  | empty => simp [modulus]
  | @insert q S h ih =>
    have hp := hs q (mem_insert_self _ _)
    have ht : ∀ r ∈ S, r.Prime := fun r hr => hs _ (mem_insert_of_mem hr)
    have hc : q.Coprime (modulus S) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      Nat.coprime_primes hp (ht r hr) |>.mpr (by rintro rfl; contradiction)
    let _ : NeZero q := ⟨hp.ne_zero⟩
    let _ : NeZero (modulus S) := ⟨(prod_pos fun i hi => (ht i hi).pos).ne'⟩
    have he : modulus (insert q S) = q*modulus S := prod_insert h
    rw [he,prod_insert h,←ih ht]
    refine Eq.trans ?_ (pair_crt hc (W q) (fun i => ∏ r ∈ S, W r i))
    refine sum_congr rfl fun i _ => ?_
    rw [prod_insert h,periodic]

#print axioms complete
end
end FourSelmer.Diag
