import SymbolReader

/-! The actual affine family has a single sorted factor enumeration.
Its large-prime cutoff supplies the short-solution separation at p. -/
open Finset Real FourSelmer.Replace FourSelmer.Short FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {h j t U p : ℕ} {B Q P I : Finset ℕ} {X F : ℝ} {l k : ℤ}

def sorted (hf : Squarefree U) (ht : U.primeFactors.card = t) : Factors U t where
  free := hf
  s := (U.primeFactors.orderEmbOfFin ht).toEmbedding
  full := U.primeFactors.image_orderEmbOfFin_univ ht

def bitsAt (t U q : ℕ) : Bits (Fin t) :=
  if e : Squarefree U ∧ U.primeFactors.card = t then (sorted e.1 e.2).col q else 0

lemma bits_eq (hf : Squarefree U) (ht : U.primeFactors.card = t) :
    bitsAt t U = (sorted hf ht).col := by
  funext q
  rw [bitsAt,dite_eq_left ⟨hf,ht⟩]

structure Scope (P Q : Finset ℕ) (l k : ℤ) (h : ℕ) : Prop where
  pool : Pool8 h Q
  slope : ∀ q ∈ Q, (l : ZMod q) ≠ 0
  prime : ∀ p ∈ P, p.Prime
  odd : ∀ p ∈ P, Odd p
  free : ∀ p ∈ P, Squarefree (affineValue l k p)
  oddN : ∀ p ∈ P, Odd (affineValue l k p)
  positive : ∀ p ∈ P, 0 < l*(p:ℤ)+k
  large : ∀ p ∈ P, ∀ I ⊆ Q, I.card ≤ 2*h → 2*modulus I ≤ p^2

theorem scope (r : Range X F h j) (a : AffineSample B P l k F X)
    (u : Supported B l k F X) (low : ∀ p ∈ P, X ≤ F*p)
    [NeZero (8 * ∏ b ∈ B, b)] (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h) :
    Scope P Q l k h := by
  have H : Pool8 h Q := e.symm ▸ Pool8.of_classes (dvd_mul_right 8 _) B h
  refine ⟨H,?_,a.primes,?_,a.sf,a.odd,a.positive,fun p hp I hI hc =>
    r.left_large (H.size hI hc) (low p hp)⟩
  · intro q hq
    let _ : Fact q.Prime := ⟨(H.basic _ hq).1⟩
    rw [e] at hq
    have hq' := ((mem_primePool _ _ _ _).mp hq).2.2.2
    have c := classes_allowed (M:=8 * ∏ b ∈ B, b) (dvd_mul_right _ _) B
    exact (cast_unit (u.co ((ZMod.isUnit_iff_coprime q _).mp (c.units _ hq'))).1).ne_zero
  · intro p hp
    have ht := r.tiny
    have hc := (cap_mono h (by norm_num : (1:ℝ) ≤ 321)).trans r.high
    apply (a.primes _ hp).odd_of_ne_two
    rintro h2
    subst p
    have hx := sq_sqrt (zero_le_one.trans r.hx)
    have hh := low 2 hp
    have hf := r.hf
    norm_num at hh
    nlinarith [sq_nonneg (√X-1)]

namespace Scope
variable (a : Scope P Q l k h)
include a
lemma left {p : ℕ} (hp : p ∈ P) (hs : ∀ q ∈ I, jacobiSym (p:ℤ) q = 1) :
    Eligible I p :=
  ⟨left_conditions (a.prime _ hp) hs,(a.prime _ hp).squarefree,a.odd _ hp⟩

lemma right {p : ℕ} (hp : p ∈ P)
    (ht : (affineValue l k p).primeFactors.card = t)
    (hs : ∀ q ∈ I, jacobiSym (affineValue l k p:ℤ) q = 1)
    (he : ∑ q ∈ I, bitsAt t (affineValue l k p) q = 0) :
    Eligible I (affineValue l k p) := by
  have hf := a.free _ hp
  rw [bits_eq hf ht] at he
  exact ⟨right_conditions (sorted hf ht) hs he,hf,a.oddN _ hp⟩
end Scope

#print axioms scope
#print axioms Scope.right
end
end FourSelmer.NormGrid
