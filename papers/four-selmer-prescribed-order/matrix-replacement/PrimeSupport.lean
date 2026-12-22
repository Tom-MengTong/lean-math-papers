import SplitRoots

/-! The twisting-prime pool supplies all splitting at the moving
prime and a uniform size bound for every source divisor. -/
open Finset Real FourSelmer.Replace FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
variable {h j n p q s : ℕ} {I Q : Finset ℕ} {m : List ℕ} {X F : ℝ}

structure Pool8 (h : ℕ) (Q : Finset ℕ) : Prop where
  basic : Pool ⌊cutoff h⌋₊ Q
  eight : ∀ q ∈ Q, q % 8 = 1

namespace Pool8
lemma of_classes {M : ℕ} [NeZero M] (hM : 8 ∣ M) (B : Finset ℕ) (h : ℕ) :
    Pool8 h (window (classes M B) h) := by
  have aux (q : ℕ) (hq : q ∈ window (classes M B) h) :
      q.Prime ∧ q % 8 = 1 ∧ q ≤ ⌊cutoff h⌋₊ := by
    obtain ⟨hp,_,hu,hm⟩ := (mem_primePool _ _ _ _).mp hq
    have e : (q:ZMod M).val % 8 = 1 := (mem_filter.mp hm).2.2.1
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ hM] at e
    exact ⟨hp,e,Nat.le_floor hu⟩
  refine ⟨fun q hq => ?_,fun q hq => (aux q hq).2.1⟩
  obtain ⟨hp,e,hu⟩ := aux q hq
  exact ⟨hp,by omega,hu⟩

variable (H : Pool8 h Q)
include H
lemma two (hq : q ∈ Q) : jac q 2 = 1 := by
  have ht := H.eight q hq
  have ho := Nat.odd_iff.mpr (show q % 2 = 1 by omega)
  rw [jac,symbol,Nat.cast_ofNat,jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight,
    ite_eq_right (show q % 2 ≠ 0 by omega),ite_eq_left (Or.inl ht),Int.cast_one]

lemma in_tuple (hm : m ∈ tuples n Q) : Pool ⌊cutoff h⌋₊ m.toFinset :=
  H.basic.restrict fun q hq => ((mem_tuples _ _ _).mp hm).2.1 q (List.mem_toFinset.mp hq)

lemma together (hm : m ∈ tuples n Q) (hs : s ∈ m) (hq : q ∈ m)
    (hd : s ≠ q) : jacobiSym (s:ℤ) q = 1 := by
  obtain ⟨_,hQ,hp⟩ := (mem_tuples _ _ _).mp hm
  let R (x y : ℕ) := x ≠ y → jacobiSym (x:ℤ) y = 1
  have h1 : ∀ x ∈ m, R x x := fun _ _ he => False.elim (he rfl)
  have h2 : m.Pairwise R := by
    refine List.Pairwise.imp_of_mem (fun {x y} a b e _ => ?_) hp
    have ht := (H.basic y (hQ y b)).2.1
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (H.basic x (hQ x a)).2.1
      (Nat.odd_iff.mpr (show y % 2 = 1 by omega))]
    exact e
  have h3 : m.Pairwise (flip R) := by
    apply hp.imp
    intro _ _ e _
    exact e
  exact List.Pairwise.forall_of_forall_of_flip h1 h2 h3 hs hq hd

lemma size (hi : I ⊆ Q) (hn : I.card ≤ 2*h) : (modulus I:ℝ) ≤ cap h 160 := by
  rw [modulus,Nat.cast_prod]
  calc
    _ ≤ ∏ _ ∈ I, cutoff h := prod_le_prod₀ (fun a _ => by positivity)
      fun a ha => (Nat.cast_le.mpr (H.basic a (hi ha)).2.2).trans (Nat.floor_le (exp_pos _).le)
    _ ≤ (cutoff h)^(2*h) := by
      rw [prod_const]; exact pow_le_pow_right₀ (one_le_exp (by positivity)) hn
    _ = _ := by
      rw [cutoff,←exp_nat_mul,cap]
      push_cast
      congr 1
      ring

end Pool8

lemma product_symbol (hs : ∀ s ∈ I, jacobiSym (s:ℤ) q = 1) :
    jacobiSym (modulus I:ℤ) q = 1 := by
  induction I using Finset.induction_on with
  | empty => simp [modulus,jacobiSym.one_left]
  | @insert s I hn ih =>
    change jacobiSym ((∏ a ∈ insert s I, a : ℕ):ℤ) q = 1
    rw [prod_insert hn,Int.natCast_mul,jacobiSym.mul_left,hs s (mem_insert_self _ _),one_mul]
    exact ih fun a ha => hs a (mem_insert_of_mem ha)

lemma source_split (H : Pool8 h Q) (hi : I ⊆ Q) (hq : q ∈ Q)
    (hs : ∀ s ∈ I, jacobiSym (s:ℤ) q = 1) :
    ∀ s : ℕ, s.Prime → s ∣ 2*modulus I → jac q s = 1 := by
  intro a ha hd
  rcases ha.dvd_mul.mp hd with he|he
  · have eq := (Nat.prime_dvd_prime_iff_eq ha Nat.prime_two).mp he
    exact eq.symm ▸ H.two hq
  · have hI := H.basic.restrict hi
    have hm := Nat.mem_primeFactors.mpr ⟨ha,he,hI.pos.ne'⟩
    rw [factors_eq hI] at hm
    rw [jac,symbol,hs _ hm,Int.cast_one]

lemma Range.left_large (r : Range X F h j) (ha : (s:ℝ) ≤ cap h 160)
    (hP : X ≤ F*p) : 2*s ≤ p^2 := by
  have ht := r.tiny
  have hF := r.hf
  have hX := zero_lt_one.trans_le r.hx
  have hc := (cap_mono h (by norm_num : (1:ℝ) ≤ 321)).trans r.high
  have hs : 2*s ≤ X := by
    calc
      (2:ℝ)*s ≤ cap h 1 * cap h 160 := by
        exact mul_le_mul (cap_two r.hh) ha (by positivity) (cap_pos _ _).le
      _ ≤ √X := by
        rw [cap_mul]
        exact (cap_mono h (by norm_num)).trans r.high
      _ ≤ X := by nlinarith [r.hx,sq_sqrt hX.le]
  have hp : √X ≤ (p:ℝ) := by
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hX)
    rw [mul_self_sqrt hX.le]
    exact hP.trans (mul_le_mul_of_nonneg_right (by linarith : F ≤ √X) (by positivity))
  exact_mod_cast (hs.trans ((sq_sqrt hX.le).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg X) hp 2)))

#print axioms Pool8.together
#print axioms source_split
#print axioms Range.left_large
end
end FourSelmer.NormGrid
