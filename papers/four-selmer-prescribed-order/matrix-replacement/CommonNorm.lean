import OldNorm

/-! Produce the common norm ±2d and propagate rational norms with
unit factors. The source A may contain every prime of d. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {A h n : ℕ} {Q I : Finset ℕ} {m : List ℕ} {x y : ℚ}

lemma has_list {l : List ℕ} (e : ∀ q ∈ l, Has A (q:ℚ)) : Has A l.prod := by
  induction l with
  | nil => simpa using has_one A
  | cons q l ih =>
    rw [List.prod_cons,Nat.cast_mul]
    exact (e _ List.mem_cons_self).mul (ih (fun _ h => e _ (List.mem_cons_of_mem _ h)))

lemma has_all {u : ℕ} (hu : u ≠ 0)
    (e : ∀ q : ℕ, q.Prime → q ∣ u → Has A q) : Has A u := by
  conv_rhs => rw [←Nat.prod_primeFactorsList hu]
  refine has_list (fun q h => ?_)
  exact e q ((Nat.mem_primeFactorsList hu).mp h).1 ((Nat.mem_primeFactorsList hu).mp h).2

structure Safe (I : Finset ℕ) (x : ℚ) : Prop where
  has : Has (modulus I) x
  units : ∀ p ∈ I, ∀ [Fact p.Prime], ‖(x:ℚ_[p])‖ = 1

lemma Safe.mul (hx : Safe I x) (hy : Safe I y) : Safe I (x*y) :=
  ⟨hx.has.mul hy.has,fun p h _ => by rw [Rat.cast_mul,norm_mul,hx.units _ h,hy.units _ h,one_mul]⟩

lemma Safe.pos : Safe I 1 := ⟨has_one _,fun _ _ _ => by simp⟩

lemma Safe.minus (hx : Safe I x) (H : Pool8 h Q) (hi : I ⊆ Q) (hn : I.Nonempty) :
    Safe I (-x) :=
  ⟨by simpa only [neg_one_mul] using (has_neg H hi hn).mul hx.has,
   fun _ h _ => by rw [Rat.cast_neg,norm_neg,hx.units _ h]⟩

lemma has_radical (ha : A ≠ 0) : Has A (-(A:ℚ)) := by
  have he : (0:ℚ)^2-A*1^2 = -(A:ℚ) := by ring
  exact ⟨⟨_,_,he.trans_ne (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha))⟩,he⟩

theorem common (H : Pool8 h Q) (hm : m ∈ tuples n Q) (hi : I ⊆ m.toFinset)
    (hn : I.Nonempty) :
    Has (modulus I) (2*twist m) ∧ Has (modulus I) (-(2*twist m)) := by
  have hs := hi.trans (from_tuple hm)
  let J := m.toFinset \ I
  have g := H.in_tuple hm
  have hJ : Has (modulus I) (modulus J) := by
    have g' := g.restrict (show J ⊆ m.toFinset from sdiff_subset)
    refine has_all g'.sqfree.ne_zero ?_
    intro q hq hd
    obtain ⟨he,hne⟩ := mem_sdiff.mp (factor_mem g' hq hd)
    exact has_odd H hs hn hq (hq.odd_of_ne_two (by
        have := H.eight _ (from_tuple hm he); omega))
      (fun r hr => H.together hm (List.mem_toFinset.mp he) (List.mem_toFinset.mp (hi hr))
        (by rintro rfl; exact hne hr))
  have ht : twist m = modulus J * modulus I := (prod_sdiff hi).symm
  have h0 := (has_two H hs hn).mul (hJ.mul (has_radical (g.restrict hi).sqfree.ne_zero))
  have hm' : Has (modulus I) (-(2*twist m)) := by
    rw [ht,Nat.cast_mul]
    simpa only [mul_neg] using h0
  exact ⟨by simpa only [neg_one_mul,neg_neg] using (has_neg H hs hn).mul hm',hm'⟩

#print axioms common
end
end FourSelmer.Place
