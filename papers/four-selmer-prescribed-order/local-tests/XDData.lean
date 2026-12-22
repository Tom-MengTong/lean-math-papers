import XDOld
import XDRational
import XDColumns
import ITPrime

/-! Common arithmetic data for the two applications. The odd part
of L*K may have repeated prime factors. The symbols p,N,D,L,K
denote the prime, the affine value, twist, absolute slope and shift. -/
open Finset
noncomputable section
namespace FourSelmer.Local

structure BaseRow (p N D L K : ℕ) (U V : ℚ) : Prop where
  prime : p.Prime
  p2 : p ≠ 2
  free : Squarefree N
  odd : Odd N
  nprime : ¬p ∣ N
  slope : L ≠ 0
  shift : K ≠ 0
  noP : ¬p ∣ L*K
  noN : N.Coprime (L*K)
  sf : Squarefree D
  away : D.Coprime (p*N)
  old : D.Coprime (2*L*K)
  left : U = ↑(2*D*L*p)
  right : V = ↑(2*D*N) ∨ V = -(↑(2*D*N):ℚ)
  outer : U+V = ↑(2*D*K) ∨ U+V = -(↑(2*D*K):ℚ)

structure SplitRow (p N D L K : ℕ) (U V : ℚ) : Prop extends BaseRow p N D L K U V where
  pool : ∀ q ∈ D.primeFactors, q % 8 = 1
  common : ∀ q ∈ D.primeFactors, ∀ [Fact q.Prime], ∀ r : ℕ,
    r.Prime → r ∣ 2*L*K → IsSquare (r:ℚ_[q])
  peers : ∀ q ∈ D.primeFactors, ∀ [Fact q.Prime], ∀ r ∈ D.primeFactors,
    r ≠ q → IsSquare (r:ℚ_[q])

variable {p N D L K q : ℕ} {U V a b c : ℚ}

lemma val_zero {n : ℕ} (e : a = n ∨ a = -(n:ℚ)) (hn : ¬q ∣ n) :
    padicValRat q a = 0 := by
  rw [Family.val_sign q e,multiplicity_eq_zero_of_not_dvd hn,Int.natCast_zero]

lemma val_one {m n : ℕ} (e : a = ↑(m*n) ∨ a = -(↑(m*n):ℚ)) (hm : m ≠ 0)
    (hn : Squarefree n) (hp : q.Prime) (h : q ∣ n) (h' : ¬ q ∣ m) :
    padicValRat q a = 1 := by
  rw [Family.val_sign q e,Nat.multiplicity_eq_factorization hp,Nat.factorization_mul hm hn.ne_zero,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h',
    Nat.factorization_eq_one_of_squarefree hn hp h,zero_add,Int.natCast_one]

lemma no_pair {m n : ℕ} (hp : q.Prime) (h : ¬q ∣ m) (h' : ¬q ∣ n) :
    ¬ q ∣ m*n := fun e => (hp.dvd_mul.mp e).elim h h'

lemma BaseRow.ne_outer (g : BaseRow p N D L K U V) : 2*L*K ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by decide) g.slope) g.shift

lemma BaseRow.dN (g : BaseRow p N D L K U V) : D.Coprime N :=
  (Nat.coprime_mul_iff_right.mp g.away).2

lemma BaseRow.dP (g : BaseRow p N D L K U V) : D.Coprime p :=
  (Nat.coprime_mul_iff_right.mp g.away).1

lemma BaseRow.outer_old (g : BaseRow p N D L K U V) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ D) : ¬ q ∣ 2*L*K :=
  hq.coprime_iff_not_dvd.mp (g.old.of_dvd_left hd)

#print axioms val_one
end FourSelmer.Local
