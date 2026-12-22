import XDTests

/-! Under the span condition no affine prime can remain in a normalized
first coordinate. This direction uses the local equations at the twisting
primes only, after the support restrictions at good places. -/
open Finset
noncomputable section
namespace FourSelmer.Local
variable {p N D L K r q : ℕ} {U V a b c : ℚ} {m : List ℕ}

lemma On.enlarge {s t : ℕ} (h : On s a) (u : s ∣ t) : On t a :=
  ⟨h.1,fun _ hq he => h.2 _ hq (fun d => he (d.trans u))⟩

lemma BaseRow.at_other (g : BaseRow p N D L K U V) (e : q ∈ N.primeFactors) :
    ¬ q ∣ D :=
  (Nat.prime_of_mem_primeFactors e).coprime_iff_not_dvd.mp
    (g.dN.symm.of_dvd_left (Nat.mem_primeFactors.mp e).2.1)

namespace SplitRow
variable (g : SplitRow p N D L K U V) (t : EveryTriple U V a b c)
    (normP : padicValRat p a % 2 = 0)
include g t normP

lemma symbol (e : q ∈ D.primeFactors) (hN : jacobiSym (N:ℤ) q = 1) :
    jacobiSym (modulus (cut N (strip D a)):ℤ) q = 1 := by
  have hq := Nat.prime_of_mem_primeFactors e
  let _ : Fact q.Prime := ⟨hq⟩
  have nq : q ≠ 2 := by have := g.pool q e;omega
  have hc : ¬ q ∣ N := hq.coprime_iff_not_dvd.mp (g.dN.of_dvd_left (Nat.mem_primeFactors.mp e).2.1)
  have z := g.old_sq e ((g.first_old t normP).enlarge (dvd_mul_right _ _))
  have u := (g.read e t normP).2.mpr (.inr hN)
  rw [strip,Rat.cast_mul,Rat.cast_natCast,mul_comm] at z
  exact (nat_symbol nq (fun hv => hc (hv.trans (cut_dvd _ _)))).mp
    (sq_drop (Rat.cast_ne_zero.mpr (strip_ne _ t.ha)) z u)

variable (eq : D.primeFactors = m.toFinset) (sp : Spans N m)
    (hr : r ∈ N.primeFactors) (normR : padicValRat r a % 2 = 0)
include eq sp hr normR

lemma erase : cut N (strip D a) = ∅ := by
  have no : r ∉ cut N (strip D a) := by
    rw [cut_member hr,strip_outside t.ha (Nat.prime_of_mem_primeFactors hr) (g.at_other hr),normR]
    decide
  refine erase_support g.free hr (cut_sub _ _) no sp ?_ ?_
  · intro q hq
    have e : q ∈ D.primeFactors := eq.symm ▸ List.mem_toFinset.mpr hq
    have hd := (Nat.mem_primeFactors.mp e).2.1
    exact (g.dN.of_dvd_left hd).symm
  intro q hq
  exact g.symbol t normP (eq.symm ▸ List.mem_toFinset.mpr hq)

lemma normalized :
    On (2*L) (strip D a) ∧ On (2*K) (strip D c) ∧
    ∀ q ∈ N.primeFactors, padicValRat q a % 2 = 0 := by
  have he := g.erase t normP eq sp hr normR
  have hy (q : ℕ) (hq : q ∈ N.primeFactors) : padicValRat q a % 2 = 0 := by
    have hn : q ∉ cut N (strip D a) := by rw [he];simp
    rw [cut_member hq,strip_outside t.ha (Nat.prime_of_mem_primeFactors hq) (g.at_other hq)] at hn
    omega
  have s := g.first_old t normP
  rw [strip,he,show modulus ∅ = 1 by simp [modulus],Nat.cast_one,mul_one] at s
  exact ⟨s,g.third_old t hy,hy⟩

#print axioms normalized
end SplitRow
end FourSelmer.Local
