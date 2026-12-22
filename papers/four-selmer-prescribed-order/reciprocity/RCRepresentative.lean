import RCSym
import PointReduce
import SplitRead

/-! A fixed-branch version of reciprocity. The product of two source
points of norm U has norm U², which is a norm on the target side
even when U is not. This avoids any denominator condition. -/
open Finset FourSelmer.Replace FourSelmer.Short FourSelmer.NormGrid
namespace FourSelmer.Place
open scoped Classical

theorem same_norm_fixed_branch {h n : ℕ} {I J Q : Finset ℕ} {m : List ℕ}
    (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (hi : I ⊆ m.toFinset) (hj : J ⊆ m.toFinset)
    (a c : Point (modulus I)) (he : a.N = c.N) (b : Choices) :
    a.product b (modulus J) = c.product b (modulus J) := by
  let z : Point (modulus J) := ⟨c.N,0,by simpa using pow_ne_zero 2 c.N_ne⟩
  have hz : z.N = c.N * c.N := by simp [z,Point.N,pow_two]
  have eq := Recip.independent H hm hi hj (a.mul c) (c.mul c) z
    (by rw [Point.N_mul,he,hz]) (by rw [Point.N_mul,hz]) b b
  have hn := (Recip.allowed H hm hj).nz
  rw [Point.product_mul _ _ _ hn,Point.product_mul _ _ _ hn] at eq
  exact mul_right_cancel₀ (right_ne_zero_of_mul
    (show c.product b (modulus J) * c.product b (modulus J) ≠ 0 by
      rw [c.product_square b hn]; exact one_ne_zero)) eq

theorem short_fixed_point {h U t : ℕ} {I Q : Finset ℕ}
    (H : Pool8 h Q) (b : Choices) (g : Ready h I U) (hs : I ⊆ Q)
    (f : Factors U t) (e : Bits (Fin t)) :
    ∃ x : Primitive (f.signed (datum b g) e), ∃ D : ℕ,
      D ∣ U ∧ 0 < D ∧ D^2 < 2 * modulus I ∧
      (U.Prime → 2 * modulus I ≤ U^2 → D = 1) ∧
      ∀ q ∈ Q, q ∉ I → (∀ s ∈ I, jacobiSym (s:ℤ) q = 1) →
        ¬ q ∣ U → ¬ q ∣ x.z →
        walsh e (f.col q) * moving H b I U q =
          jac q D * numerator q (b.atPrime (modulus I) q) (x.x,x.y) := by
  obtain ⟨x⟩ := (f.signed (datum b g) e).solution
  obtain ⟨hD,_,hpD,hbD⟩ := bounded_correction (datum b g) f e x
  refine ⟨x,_,hD,hpD,hbD,no_correction (datum b g) f e x,?_⟩
  intro q hq hi ht hu hz
  have hp := (H.basic _ hq).1
  let : Fact q.Prime := ⟨hp⟩
  have hr := product_symbol ht
  have h4 := (H.basic _ hq).2.1
  have test : Test q (modulus I) U (b.atPrime (modulus I) q) := by
    refine ⟨b.sq _ _ hp hr,(move_assumptions H g q (mem_sdiff.mpr ⟨hq,hi⟩)).2.1,
      mt (CharP.cast_eq_zero_iff (ZMod q) q U).mp hu,?_,source_split H hs hq ht⟩
    rw [symbol,jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one h4)),
      ZMod.χ₄_nat_one_mod_four h4,Int.cast_one]
  rw [moving,dite_eq_left g,T_value (pick H b g) b rfl h4 hp test (b.ne hp hr)
    (pick_good H b g hq hi)]
  exact value_corrected (datum b g) test (b.ne hp hr) f e x hz

/-- Lemma 4.3, with a single short solution for every rational norm
point and every admissible target. Only the short denominator is tested. -/
theorem short_any_point {h n U t : ℕ} {I Q : Finset ℕ} {m : List ℕ}
    (H : Pool8 h Q) (hm : m ∈ tuples n Q) (hi : I ⊆ m.toFinset)
    (b : Choices) (g : Ready h I U) (f : Factors U t) (e : Bits (Fin t)) :
    ∃ x : Primitive (f.signed (datum b g) e), ∃ D : ℕ,
      D ∣ U ∧ 0 < D ∧ D^2 < 2 * modulus I ∧
      (U.Prime → 2 * modulus I ≤ U^2 → D = 1) ∧
      ∀ a : Point (modulus I), a.N = U →
      ∀ q ∈ m.toFinset, q ∉ I → ¬ q ∣ U → ¬ q ∣ x.z →
        walsh e (f.col q) * a.product b q =
          jac q D * numerator q (b.atPrime (modulus I) q) (x.x,x.y) := by
  have sub : m.toFinset ⊆ Q := from_tuple hm
  obtain ⟨x,D,dv,pos,sz,one,read⟩ := short_fixed_point H b g (hi.trans sub) f e
  refine ⟨x,D,dv,pos,sz,one,?_⟩
  intro a ha q hq hI hu hx
  have ht : ∀ s ∈ I, jacobiSym (s:ℤ) q = 1 := fun s hs =>
    H.together hm (List.mem_toFinset.mp (hi hs)) (List.mem_toFinset.mp hq)
      (fun eq => hI (eq ▸ hs))
  have eq := same_norm_fixed_branch H hm hi (singleton_subset_iff.mpr hq)
    a (Point.reduced (pick H b g)) (ha.trans (Point.reduced_N _).symm) b
  rw [show modulus {q} = q by simp [modulus],Point.moving_product] at eq
  rw [eq]
  exact read q (sub hq) hI ht hu hx

#print axioms same_norm_fixed_branch
#print axioms short_any_point
end FourSelmer.Place
