module

public import CasselsRelations.Symbols
import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section
/-! Add independent Legendre conditions at any finite set of fresh odd
primes, then choose a prime larger than a supplied bound. -/
namespace CasselsRelations.Primes
open Finset
variable {I : Type} {m a : ℕ} {s : Finset I} {q : I → ℕ}

structure System (m : ℕ) (s : Finset I) (q : I → ℕ) : Prop where
  prime : ∀ i ∈ s, (q i).Prime
  odd : ∀ i ∈ s, 2 < q i
  cop : ∀ i ∈ s, (q i).Coprime m
  inj : Set.InjOn q (↑s : Set I)

theorem System.restrict {t : Finset I} (h : System m s q) (ht : t ⊆ s) :
    System m t q :=
  ⟨fun i hi => h.prime i (ht hi), fun i hi => h.odd i (ht hi),
    fun i hi => h.cop i (ht hi),h.inj.mono (Finset.coe_subset.mpr ht)⟩

theorem System.prod_cop (h : System m s q) : m.Coprime (∏ i ∈ s, q i) :=
  Nat.Coprime.prod_right fun i hi => (h.cop i hi).symm

theorem System.prod_pos (h : System m s q) : 0 < ∏ i ∈ s, q i :=
  Finset.prod_pos fun i hi => (h.prime i hi).pos

theorem crt_bits (h : System m s q) (u : a.Coprime m) (b : I → F) :
    ∃ d, d.Coprime (m * ∏ i ∈ s, q i) ∧ d ≡ a [MOD m] ∧
      ∀ i ∈ s, nb (q i) d = b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a,by simpa using u,Nat.ModEq.refl _,by simp⟩
  | @insert i s hi ih =>
    have sub := h.restrict (Finset.subset_insert i s)
    obtain ⟨d,hd,hm,hb⟩ := ih sub
    have ii := Finset.mem_insert_self i s
    have pr := h.prime i ii
    obtain ⟨v,hv,ev⟩ := residue pr (h.odd i ii) (b i)
    have co : (q i).Coprime (m * ∏ j ∈ s, q j) := by
      refine Nat.coprime_mul_iff_right.mpr ⟨h.cop i ii,Nat.Coprime.prod_right ?_⟩
      intro j hj
      exact (Nat.coprime_primes pr (sub.prime j hj)).mpr
        fun e => hi ((h.inj ii (Finset.mem_insert_of_mem hj) e).symm ▸ hj)
    obtain ⟨x,ex,ed⟩ := Nat.chineseRemainder co v d
    refine ⟨x,?_, (ed.of_dvd (dvd_mul_right m _)).trans hm,?_⟩
    · rw [Finset.prod_insert hi,mul_left_comm]
      exact Nat.coprime_mul_iff_right.mpr ⟨coprime_congr ex hv,coprime_congr ed hd⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (nb_congr ex).trans ev
    exact (nb_congr (ed.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hj) _))).trans
      (hb j hj)

theorem ap_prime (hm : m ≠ 0) (u : a.Coprime m) (bound : ℕ) :
    ∃ l > bound, l.Prime ∧ l ≡ a [MOD m] :=
  Nat.forall_exists_prime_gt_and_modEq bound hm u

theorem prime_bits (h : System m s q) (hm : m ≠ 0)
    (u : a.Coprime m) (b : I → F) (bound : ℕ) :
    ∃ l > bound, l.Prime ∧ l ≡ a [MOD m] ∧ ∀ i ∈ s, nb (q i) l = b i := by
  obtain ⟨d,hd,em,eb⟩ := crt_bits h u b
  obtain ⟨l,gt,pr,ed⟩ := ap_prime (mul_ne_zero hm h.prod_pos.ne') hd bound
  refine ⟨l,gt,pr,(ed.of_dvd (dvd_mul_right m _)).trans em,fun i hi => ?_⟩
  exact (nb_congr (ed.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hi) _))).trans
    (eb i hi)

end CasselsRelations.Primes
