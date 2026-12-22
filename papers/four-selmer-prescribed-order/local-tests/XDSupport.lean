import XDVal

/-! First normalize at p. After removing the twist block, the moving
affine primes can occur only in the first and third coordinates. -/
namespace FourSelmer.Local
variable {p N D L K q : ℕ} {U V a b c : ℚ}

namespace BaseRow
variable (g : BaseRow p N D L K U V) (t : EveryTriple U V a b c)
    (normP : padicValRat p a % 2 = 0)
include g t

include normP in
lemma parity_p : padicValRat p b % 2 = 0 ∧ padicValRat p c % 2 = 0 := by
  let _ : Fact p.Prime := ⟨g.prime⟩
  have := (t.support_at p).2.2 g.at_p.2.1 g.at_p.2.2
  have := t.total_at p
  omega

lemma parity_N (e : q ∈ N.primeFactors) :
    padicValRat q b % 2 = 0 ∧ padicValRat q c % 2 = padicValRat q a % 2 := by
  let _ : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors e⟩
  have := (t.support_at q).2.1 (g.at_N e).1 (g.at_N e).2.2
  have := t.total_at q
  omega

include normP

lemma first_old : On (2*L) (strip N (strip D a)) := by
  refine On.shrink (On.shrink ⟨t.ha,?_⟩ g.sf.ne_zero) g.free.ne_zero
  intro q hq h
  by_cases e : q = p
  · exact e.symm ▸ normP
  obtain ⟨hd,h⟩ := no_part h
  obtain ⟨hn,h⟩ := no_part h
  obtain ⟨h₂,hl⟩ := no_part h
  let _ : Fact q.Prime := ⟨hq⟩
  have x := no_pair hq h₂ hd
  exact (t.support_at q).1 (val_zero (.inl g.left) (no_pair hq
    (no_pair hq x hl) (mt (Nat.prime_dvd_prime_iff_eq hq g.prime).mp e)))
    (val_zero g.right (no_pair hq x hn))

lemma second_old : On (2*L*K) (strip D b) := by
  refine On.shrink ⟨t.hb,?_⟩ g.sf.ne_zero
  intro q hq h
  by_cases e : q = p
  · exact e.symm ▸ (g.parity_p t normP).1
  obtain ⟨hd,h⟩ := no_part h
  obtain ⟨h,hk⟩ := no_part h
  obtain ⟨h₂,hl⟩ := no_part h
  let _ : Fact q.Prime := ⟨hq⟩
  have x := no_pair hq h₂ hd
  exact (t.support_at q).2.1 (val_zero (.inl g.left) (no_pair hq
    (no_pair hq x hl) (mt (Nat.prime_dvd_prime_iff_eq hq g.prime).mp e)))
    (val_zero g.outer (no_pair hq x hk))

omit normP in
lemma third_old (sn : ∀ q ∈ N.primeFactors, padicValRat q a % 2 = 0) :
    On (2*K) (strip D c) := by
  refine On.shrink ⟨t.hc,?_⟩ g.sf.ne_zero
  intro q hq h
  by_cases en : q ∣ N
  · have e := Nat.mem_primeFactors.mpr ⟨hq,en,g.free.ne_zero⟩
    exact (g.parity_N t e).2.trans (sn _ e)
  obtain ⟨hd,h⟩ := no_part h
  obtain ⟨h₂,hk⟩ := no_part h
  let _ : Fact q.Prime := ⟨hq⟩
  have x := no_pair hq h₂ hd
  exact (t.support_at q).2.2 (val_zero g.right (no_pair hq x en))
    (val_zero g.outer (no_pair hq x hk))

#print axioms first_old
#print axioms second_old
#print axioms third_old
end BaseRow
end FourSelmer.Local
