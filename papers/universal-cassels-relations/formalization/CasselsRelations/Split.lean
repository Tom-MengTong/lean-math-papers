module

public import CasselsRelations.Progressions
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-! Proposition 4.2, split positions. I indexes the old primes and J the
desired split factors. At insertion we prescribe the column at the earlier
primes. Reciprocity, including its sign, then supplies the row. -/
namespace CasselsRelations.Primes
open Finset
variable {I J : Type} [Fintype I]

structure Old (I : Type) [Fintype I] where
  p : I → ℕ
  sys : System 40 univ p
  d : ℕ
  class40 : d ≡ 13 [MOD 40]
  unit : d.Coprime (40 * ∏ i, p i)

def Old.M (o : Old I) := 40 * ∏ i, o.p i

theorem Old.pos (o : Old I) : 0 < o.M := Nat.mul_pos (by decide) o.sys.prod_pos

theorem Old.dvd (o : Old I) : 40 ∣ o.M := dvd_mul_right _ _

theorem Old.old_dvd (o : Old I) (i : I) : o.p i ∣ o.M :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem o.p (mem_univ i)) _

theorem System.squarefree {s : Finset J} {q : J → ℕ} {m : ℕ} (h : System m s q) :
    Squarefree (∏ j ∈ s, q j) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun i hi j hj ne => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (h.prime i hi) (h.prime j hj)).mpr
        (fun e => ne (h.inj hi hj e))))
    fun j hj => (h.prime j hj).prime.squarefree

def mod40 (e : F) : ℕ := if e = 0 then 1 else 11

theorem mod40_prop {x : ℕ} {e : F} (h : x ≡ mod40 e [MOD 40]) :
    x%5 = 1 ∧ eps x = e ∧ x%8 = (if e = 0 then 1 else 3) := by
  have a := h.of_dvd (show 5 ∣ 40 by decide)
  have b := h.of_dvd (show 4 ∣ 40 by decide)
  have c := h.of_dvd (show 8 ∣ 40 by decide)
  unfold eps
  rw [show x%5 = _ from a,show x%4 = _ from b,show x%8 = _ from c]
  rcases binary e with rfl|rfl <;> decide

structure Request (I J : Type) where
  e : J → F
  v : I → J → F
  R : J → J → F
  law : ∀ i j, i ≠ j → R i j = e i * e j + R j i

structure SplitOn (o : Old I) (t : Request I J) (s : Finset J) (q : J → ℕ) : Prop where
  sys : System o.M s q
  large : ∀ j ∈ s, o.M < q j
  cls : ∀ j ∈ s, q j ≡ mod40 (t.e j) [MOD 40]
  old : ∀ j ∈ s, ∀ i, nb (o.p i) (q j) = t.v i j
  off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → nb (q i) (q j) = t.R i j

theorem split (o : Old I) (t : Request I J) (s : Finset J) :
    ∃ q, SplitOn o t s q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,⟨⟨by simp,by simp,by simp,by simp⟩,by simp,by simp,by simp,by simp⟩⟩
  | @insert j s hj ih =>
    obtain ⟨q,h⟩ := ih
    have u : (mod40 (t.e j)).Coprime 40 := by unfold mod40; split <;> decide
    obtain ⟨d,hd,dc,db⟩ := crt_bits o.sys u (fun i => t.v i j)
    obtain ⟨l,gt,pr,lc,lb⟩ := prime_bits h.sys o.pos.ne' hd
      (fun i => t.R i j) (max o.M (s.sup q))
    have lg : o.M < l := (le_max_left _ _).trans_lt gt
    have l2 : 2 < l := lt_of_lt_of_le (by decide : 2 < 40)
      ((Nat.le_of_dvd o.pos o.dvd).trans lg.le)
    have lco : l.Coprime o.M := coprime_congr lc hd
    have ne (i) (hi : i ∈ s) : q i ≠ l :=
      ((Finset.le_sup (f := q) hi).trans_lt ((le_max_right _ _).trans_lt gt)).ne
    have cl := (lc.of_dvd o.dvd).trans dc
    let f := Function.update q j l
    have fj : f j = l := Function.update_self _ _ _
    have fi (i) (hi : i ∈ s) : f i = q i :=
      Function.update_of_ne (show i ≠ j from fun eq => hj (eq ▸ hi)) _ _
    have col (i) (hi : i ∈ s) : nb (q i) l = t.R i j := lb i hi
    have row (i) (hi : i ∈ s) : nb l (q i) = t.R j i := by
      rw [reciprocity (h.sys.prime i hi) pr (h.sys.odd i hi) l2 (ne i hi),
        (mod40_prop (h.cls i hi)).2.1,(mod40_prop cl).2.1,col i hi,mul_comm,
        ← t.law j i (fun eq => hj (eq.symm ▸ hi))]
    refine ⟨f,⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rwa [fj]
      · rw [fi i hi]; exact h.sys.prime i hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rwa [fj]
      · rw [fi i hi]; exact h.sys.odd i hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rwa [fj]
      · rw [fi i hi]; exact h.sys.cop i hi
    · intro i hi k hk eq
      rcases mem_insert.mp hi with rfl|si <;> rcases mem_insert.mp hk with rfl|sk
      · rfl
      · rw [fj,fi k sk] at eq; exact False.elim (ne k sk eq.symm)
      · rw [fi i si,fj] at eq; exact False.elim (ne i si eq)
      · rw [fi i si,fi k sk] at eq; exact h.sys.inj si sk eq
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rwa [fj]
      · rw [fi i hi]; exact h.large i hi
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rwa [fj]
      · rw [fi i hi]; exact h.cls i hi
    · intro i hi k
      rcases mem_insert.mp hi with rfl|hi
      · rw [fj,nb_congr (lc.of_dvd (o.old_dvd k))]; exact db k (mem_univ k)
      · rw [fi i hi]; exact h.old i hi k
    · intro i hi k hk diff
      rcases mem_insert.mp hi with rfl|si <;> rcases mem_insert.mp hk with rfl|sk
      · exact False.elim (diff rfl)
      · rw [fj,fi k sk]; exact row k sk
      · rw [fi i si,fj]; exact col i si
      · rw [fi i si,fi k sk]; exact h.off i si k sk diff

end CasselsRelations.Primes
