import XDData

/-! Distances at the two moving types and the full twist support. -/
namespace FourSelmer.Local
variable {p N D L K q : ℕ} {U V a b c : ℚ}

lemma not_two (hp : q.Prime) (h : q ≠ 2) : ¬ q ∣ 2 :=
  fun e => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e)

lemma away_two {n : ℕ} (h : Odd n) (hq : q ∣ n) : q ≠ 2 := by
  rintro rfl
  rw [Nat.dvd_iff_mod_eq_zero] at hq
  rw [Nat.odd_iff] at h
  omega

lemma no_part {m n : ℕ} (h : ¬q ∣ m*n) : (¬q ∣ m) ∧ ¬q ∣ n :=
  ⟨fun e => h (dvd_mul_of_dvd_left e _),fun e => h (dvd_mul_of_dvd_right e _)⟩

namespace BaseRow
variable (g : BaseRow p N D L K U V)
include g

lemma at_p : padicValRat p U = 1 ∧ padicValRat p V = 0 ∧ padicValRat p (U+V) = 0 := by
  have h := no_pair g.prime (not_two g.prime g.p2)
    (g.prime.coprime_iff_not_dvd.mp g.dP.symm)
  obtain ⟨a,b⟩ := no_part g.noP
  exact ⟨val_one (.inl g.left) (mul_ne_zero (mul_ne_zero (by decide) g.sf.ne_zero) g.slope)
    g.prime.squarefree g.prime (dvd_refl _) (no_pair g.prime h a),
    val_zero g.right (no_pair g.prime h g.nprime),val_zero g.outer (no_pair g.prime h b)⟩

lemma at_N (e : q ∈ N.primeFactors) :
    padicValRat q U = 0 ∧ padicValRat q V = 1 ∧ padicValRat q (U+V) = 0 := by
  obtain ⟨hq,hn,_⟩ := Nat.mem_primeFactors.mp e
  have h := no_pair hq (not_two hq (away_two g.odd hn))
    (hq.coprime_iff_not_dvd.mp (g.dN.symm.of_dvd_left hn))
  obtain ⟨a,b⟩ := no_part (hq.coprime_iff_not_dvd.mp (g.noN.of_dvd_left hn))
  have hqp : ¬q ∣ p := fun t => g.nprime ((Nat.prime_dvd_prime_iff_eq hq g.prime).mp t ▸ hn)
  exact ⟨val_zero (.inl g.left) (no_pair hq (no_pair hq h a) hqp),
    val_one g.right (mul_ne_zero (by decide) g.sf.ne_zero) g.free hq hn h,
    val_zero g.outer (no_pair hq h b)⟩

lemma at_D (e : q ∈ D.primeFactors) :
    padicValRat q U = 1 ∧ padicValRat q V = 1 ∧ padicValRat q (U+V) = 1 := by
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp e
  obtain ⟨a,hk⟩ := no_part (g.outer_old hq hd)
  obtain ⟨h₂,hl⟩ := no_part a
  obtain ⟨hp,hn⟩ := no_part (hq.coprime_iff_not_dvd.mp (g.away.of_dvd_left hd))
  refine ⟨val_one (.inl (g.left.trans ?_))
    (mul_ne_zero (mul_ne_zero (by decide : 2 ≠ (0:ℕ)) g.slope) g.prime.ne_zero) g.sf hq hd
    (no_pair hq a hp),?_,?_⟩
  · push_cast;ring
  · have t := g.right
    rw [mul_right_comm 2 D N] at t
    exact val_one t (mul_ne_zero (by decide) g.free.ne_zero) g.sf hq hd (no_pair hq h₂ hn)
  · have t := g.outer
    rw [mul_right_comm 2 D K] at t
    exact val_one t (mul_ne_zero (by decide) g.shift) g.sf hq hd (no_pair hq h₂ hk)

#print axioms at_p
#print axioms at_N
#print axioms at_D
end BaseRow
end FourSelmer.Local
