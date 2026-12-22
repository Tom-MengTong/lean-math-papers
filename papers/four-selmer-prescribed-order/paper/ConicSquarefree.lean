import ConicLocal
import Mathlib.Data.Nat.Squarefree

/-! Complete transform estimate for the box lemma, including
imprimitive frequencies, negative coefficients and modulus one. -/
open Finset RML.ExpSum.Weil
namespace FourSelmer.Conic
noncomputable section

theorem content_dvd {m n : ℕ} (hc : m.Coprime n) (a c : ℤ) :
    content m a c * content n a c ∣ content (m*n) a c := by
  unfold content
  have h := (hc.of_dvd_left (Nat.gcd_dvd_left m (a.natAbs.gcd c.natAbs))).of_dvd_right
    (Nat.gcd_dvd_left n (a.natAbs.gcd c.natAbs))
  exact Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    (h.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

private def Good (n : ℕ) : Prop := ∀ (_ : NeZero n), Odd n → Squarefree n →
    ∀ A b a c : ℤ, IsUnit (A:ZMod n) → IsUnit (b:ZMod n) →
    ∀ t : ZMod n, IsUnit t → ‖boxSum A b a c t‖ ≤ (n.divisors.card:ℝ) *
      Real.sqrt ((n:ℝ) * content n a c)

private theorem good_one : Good 1 := by
  intro _ _ _ A b a c _ _ t _
  have h : (univ : Finset (Pair 1)) = {(0,0)} := by
    ext x; simp only [mem_univ,mem_singleton,true_iff]; exact Subsingleton.elim _ _
  rw [boxSum,h,sum_singleton]
  have hb : (0:ZMod 1) = (b:ZMod 1) := Subsingleton.elim _ _
  simp [weight,content,← hb]

private theorem good_power (p e : ℕ) (hp : Nat.Prime p) (he : 0 < e) :
    Good (p^e) := by
  by_cases h : e = 1
  · rw [h,pow_one]
    have : Fact p.Prime := ⟨hp⟩
    intro _ ho _ A b a c
    exact local_bound ho A b a c
  · intro _ _ hs
    exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hs p hp
      (by rw [← sq]; exact pow_dvd_pow p (by omega)))

private theorem split_unit {m n : ℕ} [NeZero m] [NeZero n]
    (hc : m.Coprime n) {a : ℤ} (ha : IsUnit (a:ZMod (m*n))) :
    IsUnit (a:ZMod m) ∧ IsUnit (a:ZMod n) := by
  have hu := ha.map (ZMod.chineseRemainder hc).toMonoidHom
  change IsUnit ((ZMod.chineseRemainder hc) (a:ZMod (m*n))) at hu
  rw [map_intCast] at hu
  exact Prod.isUnit_iff.mp hu

private theorem good_product (m n : ℕ) (hm : 1 < m) (hn : 1 < n) (hc : m.Coprime n)
    (hM : Good m) (hN : Good n) : Good (m*n) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  intro _ ho hs A b a c hA hb t ht
  obtain ⟨ha,ha'⟩ := split_unit hc hA
  obtain ⟨hb,hb'⟩ := split_unit hc hb
  have hx := hM inferInstance (Nat.Odd.of_mul_left ho) (fun x hx => hs x (hx.trans (dvd_mul_right _ _)))
    A b a c ha hb (left hc t) (crt_local_left_isUnit hc ht)
  have hy := hN inferInstance (Nat.Odd.of_mul_right ho) (fun x hx => hs x (hx.trans (dvd_mul_left _ _)))
    A b a c ha' hb' (right hc t) (crt_local_right_isUnit hc ht)
  have hpos : 0 < content (m*n) a c := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hg : (content m a c:ℝ) * content n a c ≤ content (m*n) a c := by
    exact_mod_cast Nat.le_of_dvd hpos (content_dvd hc a c)
  rw [box_crt hc,norm_mul,hc.card_divisors_mul,Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul hx hy (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.sqrt_mul (by positivity),mul_mul_mul_comm (m:ℝ) _ n]
  gcongr

theorem bound {n : ℕ} [NeZero n] (ho : Odd n) (hs : Squarefree n)
    (A b a c : ℤ) (hA : IsUnit (A:ZMod n)) (hb : IsUnit (b:ZMod n))
    (t : ZMod n) (ht : IsUnit t) :
    ‖boxSum A b a c t‖ ≤ 2^n.primeFactors.card * Real.sqrt ((n:ℝ) * content n a c) := by
  have h0 : Good 0 := by intro h; exact False.elim (h.out rfl)
  have hd : n.divisors.card = 2^n.primeFactors.card := by
    rw [Nat.card_divisors (NeZero.ne n)]
    calc
      _ = ∏ _ ∈ n.primeFactors, (2:ℕ) := by
        refine prod_congr rfl fun p hp => ?_
        rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp)]
      _ = _ := prod_const _
  have he := Nat.recOnPosPrimePosCoprime (motive := Good)
    good_power h0 good_one good_product n inferInstance ho hs A b a c hA hb t ht
  rwa [hd,Nat.cast_pow,Nat.cast_ofNat] at he

#print axioms bound
end
end FourSelmer.Conic
