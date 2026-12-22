import CommonNorm

/-! The window supplies fixed factors of both blocks for every
nonempty source. Negative slopes and negative offsets are permitted. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {h : ℕ} {Q I B : Finset ℕ} {F X : ℝ} {l k x : ℤ}

structure Old (Q : Finset ℕ) (l k : ℤ) : Prop where
  haveL : ∀ I ⊆ Q, I.Nonempty → Safe I l
  haveK : ∀ I ⊆ Q, I.Nonempty → Safe I k

lemma old_cast (H : Pool8 h Q) (hi : I ⊆ Q) (hn : I.Nonempty)
    (hu : ∀ q ∈ I, x.natAbs.Coprime q)
    (he : ∀ p : ℕ, p.Prime → p ∣ x.natAbs → p ≠ 2 →
      ∀ q ∈ I, jacobiSym (p:ℤ) q = 1) : Safe I x := by
  have hx : x.natAbs ≠ 0 := by
    obtain ⟨q,hq⟩ := hn
    have hq' := (H.basic q (hi hq)).1
    exact fun h => hq'.ne_one (by simpa [h] using hu q hq)
  have hs : Safe I x.natAbs := by
    refine ⟨has_all hx (fun p hp hd => ?_),fun p hp _ => ?_⟩
    · by_cases h : p = 2
      · subst p; simpa using has_two H hi hn
      exact has_odd H hi hn hp (hp.odd_of_ne_two h) (he p hp hd h)
    · rw [Rat.cast_natCast,Padic.norm_natCast_eq_one_iff]
      exact (hu p hp).symm
  rcases le_total 0 x with e|e
  · have ht : (x.natAbs:ℚ) = x := by rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg e]
    rwa [←ht]
  · have ht : (x.natAbs:ℚ) = -x := by rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos e,Int.cast_neg]
    simpa [ht] using hs.minus H hi hn

theorem supported_old (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    (u : Supported B l k F X) [NeZero (8 * ∏ b ∈ B, b)]
    (hm : 8 * ∏ b ∈ B, b ≤ h)
    (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h) : Old Q l k := by
  let M := 8 * ∏ b ∈ B, b
  subst Q
  have H := Pool8.of_classes (M:=M) (dvd_mul_right _ _) B h
  have co (q : ℕ) (hq : q ∈ window (classes M B) h) := u.co
    ((ZMod.isUnit_iff_coprime q M).mp ((classes_allowed (M:=M) (dvd_mul_right _ _) B).units _
      ((mem_primePool _ _ _ _).mp hq).2.2.2))
  have he (p) (hp : Nat.Prime p) (hd : p ∣ l.natAbs*k.natAbs) (h2 : p ≠ 2)
      (q) (hq : q ∈ window (classes M B) h) : jacobiSym (p:ℤ) q = 1 := by
    have hn : ¬ p ∣ 8 := by
      rw [show 8 = (2:ℕ)^3 by decide]
      exact fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have hu := (hp.dvd_mul.mp (u.supp _ hp hd)).resolve_left hn
    have hb' : p ∈ B := by
      rw [← Nat.primeFactors_prod (s:=B) (fun b e => (hb b e).1)]
      exact Nat.mem_primeFactors.mpr ⟨hp,hu,(prod_pos fun b h => (hb b h).1.pos).ne'⟩
    exact ((actual_pool (M:=M) (dvd_mul_right _ _) (fun b h => ⟨(hb b h).2,
      dvd_mul_of_dvd_right (dvd_prod_of_mem (fun a => a) h) _⟩) hm q).mp hq).2.2.2.2 p hb'
  constructor
  · intro I hi hn
    exact old_cast H hi hn (fun q hq => (co _ (hi hq)).1)
      (fun p hp hd h q hq => he p hp (dvd_mul_of_dvd_left hd _) h q (hi hq))
  · intro I hi hn
    exact old_cast H hi hn (fun q hq => (co _ (hi hq)).2)
      (fun p hp hd h q hq => he p hp (dvd_mul_of_dvd_right hd _) h q (hi hq))

#print axioms supported_old
end
end FourSelmer.Place
