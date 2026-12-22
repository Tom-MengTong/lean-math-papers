import LongPeriod

/-! Count positive residue conditions with a nonnegative product majorant.
All full blocks, including a translated last block, have exactly known mass. -/

open Finset
namespace FourSelmer
noncomputable section

def modulus (P : Finset ℕ) := ∏ q ∈ P, q
def majorant (P : Finset ℕ) (u : ℕ) : ℝ := ∏ q ∈ P, (1 + J u q)

variable {P Q : Finset ℕ} {Z : ℕ}

theorem Pool.restrict (hq : Pool Z Q) (hp : P ⊆ Q) : Pool Z P :=
  fun q h => hq q (hp h)

theorem Pool.pos (hp : Pool Z P) : 0 < modulus P :=
  prod_pos fun p h => (hp p h).1.pos

theorem Pool.sqfree (hp : Pool Z P) : Squarefree (modulus P) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p a q b e => ?_)
    fun p a => (hp p a).1.squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p a).1 (hp q b).1).mpr e)

theorem Pool.odd (hp : Pool Z P) : Odd (modulus P) := by
  induction P using Finset.induction_on with
  | empty => simp [modulus]
  | @insert q P h ih =>
    have hr := (hp q (mem_insert_self _ _)).2.1
    rw [modulus, prod_insert h]
    exact (Nat.odd_iff.mpr (by omega : q % 2 = 1)).mul
      (ih (hp.restrict (subset_insert _ _)))

theorem Pool.big (hp : Pool Z P) (hne : P.Nonempty) : 1 < modulus P := by
  obtain ⟨q,h⟩ := hne
  exact (hp q h).1.one_lt.trans_le (Nat.le_of_dvd hp.pos (dvd_prod_of_mem (fun i => i) h))

theorem Pool.prod_J (hp : Pool Z P) (u : ℕ) :
    ∏ q ∈ P, J u q = J u (modulus P) := by
  induction P using Finset.induction_on with
  | empty => simp [modulus,J,jacobiSym.one_right]
  | @insert q P h ih =>
    have hr := hp.restrict (subset_insert q P)
    rw [prod_insert h,ih hr,show modulus (insert q P) = q * modulus P by
      unfold modulus; rw [prod_insert h]]
    unfold J
    rw [jacobiSym.mul_right' _ (hp q (mem_insert_self _ _)).1.ne_zero hr.pos.ne',Int.cast_mul]

private theorem multiples {n : ℕ} (hn : 1 < n) (hs : Squarefree n) (ho : Odd n)
    {T : ℕ} (hd : n ∣ T) (a : ℕ) : ∑ k ∈ range T, J (a+k) n = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hfull (b : ℕ) : ∑ k ∈ range n, J (b+k) n = 0 := by
    let f := fun x : ZMod n => J x.val n
    have h : ∑ x : ZMod n, f ((b : ZMod n)+x) = 0 :=
      (Equiv.sum_comp (Equiv.addLeft (b : ZMod n)) f).trans (jacobi_sum_zero hn hs ho)
    have he (i : Fin n) : ZMod.finEquiv n i = (i.val : ZMod n) := by
      cases n with
      | zero => exact Fin.elim0 i
      | succ n => exact (ZMod.natCast_zmod_val (n:=n+1) (i : ZMod (n+1))).symm
    rw [← Fin.sum_univ_eq_sum_range (fun k => J (b+k) n),← h]
    refine (sum_congr rfl (g := fun i : Fin n => f ((b : ZMod n) + ZMod.finEquiv n i)) ?_).trans
      ((ZMod.finEquiv n).toEquiv.sum_comp (fun x => f ((b : ZMod n)+x)))
    intro i _
    rw [he, ← Nat.cast_add]
    exact (J_residue _).symm
  obtain ⟨r,rfl⟩ := hd
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,sum_range_add,ih,zero_add]
    simp_rw [← add_assoc]
    exact hfull (a+n*r)

theorem majorant_full (hp : Pool Z P) {T : ℕ} (hd : modulus P ∣ T) (a : ℕ) :
    ∑ k ∈ range T, majorant P (a+k) = (T : ℝ) := by
  unfold majorant
  simp_rw [prod_one_add]
  rw [sum_comm,sum_eq_single ∅]
  · simp
  · intro R hr hn
    have h := hp.restrict (mem_powerset.mp hr)
    simp_rw [h.prod_J]
    exact multiples (h.big (nonempty_iff_ne_empty.mpr hn)) h.sqfree h.odd
      ((prod_dvd_prod_of_subset R P id (mem_powerset.mp hr)).trans hd) a
  · simp

theorem majorant_nonneg (P : Finset ℕ) (u : ℕ) : 0 ≤ majorant P u := by
  apply prod_nonneg
  intro q _
  unfold J
  rcases jacobiSym.trichotomy u q with h|h|h <;> norm_num [h]

#print axioms majorant_full
end
end FourSelmer
