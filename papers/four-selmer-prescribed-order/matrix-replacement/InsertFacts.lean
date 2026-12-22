import PrimeSupport

/-! A source supported away from the deleted index works simultaneously
for every admissible completion. The target may borrow primes from the
source, but the moving prime itself is always new. -/
open Finset Real FourSelmer.Replace FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
variable {h n q s : ℕ} {I Q : Finset ℕ} {r : List ℕ} {j : Fin (n+1)}
  {ℓ k : ℤ} {g : Gate Q ℓ k} {S : Finset ℕ} {m : ℕ → ℕ}

lemma insertion (hr : r ∈ tuples n Q) (j : Fin (n+1)) (q : ℕ) :
    (putAt j (r,q)).Perm (q :: r) :=
  List.perm_insertIdx _ _ (by rw [((mem_tuples _ _ _).mp hr).1]; omega)

lemma outside (H : Pool8 h Q) (hr : r ∈ tuples n Q)
    (hm : putAt j (r,q) ∈ tuples (n+1) Q) : q ∉ r.toFinset := by
  have ht := (insertion hr j q).nodup_iff.mp (pairwise_distinct H.basic hm)
  exact fun hq => (List.nodup_cons.mp ht).1 (List.mem_toFinset.mp hq)

lemma neighbors_all (H : Pool8 h Q) (hr : r ∈ tuples n Q)
    (hm : putAt j (r,q) ∈ tuples (n+1) Q) (hs : s ∈ r.toFinset) :
    jacobiSym (s:ℤ) q = 1 := by
  have e := insertion hr j q
  exact H.together hm (e.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hs)))
    (e.mem_iff.mpr List.mem_cons_self) (fun he => outside H hr hm (he ▸ hs))

lemma deleted_support (hr : r ∈ tuples n Q) (hi : I ⊆ r.toFinset) : I ⊆ Q :=
  fun a e => ((mem_tuples _ _ _).mp hr).2.1 a (List.mem_toFinset.mp (hi e))

lemma deleted_size (H : Pool8 h Q) (hn : n+1 = 2*h) (hr : r ∈ tuples n Q)
    (hi : I ⊆ r.toFinset) : (modulus I:ℝ) ≤ cap h 160 := by
  apply H.size (deleted_support hr hi)
  have hl := ((mem_tuples _ _ _).mp hr).1
  exact (card_le_card hi).trans ((List.toFinset_card_of_nodup (pairwise_distinct H.basic hr)).le.trans (by omega))

/-- Data that specify an admissible source on a projected set of rows. -/
structure Eligible (I : Finset ℕ) (U : ℕ) : Prop where
  conditions : Conditions I U
  free : Squarefree U
  odd : Odd U

def onDeleted (b : Choices) (H : Pool8 h Q) (hn : n+1 = 2*h)
    (hr : r ∈ tuples n Q) (hi : I ⊆ r.toFinset) (hne : I.Nonempty)
    (hg : ∀ q ∈ Q, g.allow q → putAt j (r,q) ∈ tuples (n+1) Q)
    (hc : ∀ p ∈ S, Eligible I (m p)) :
    Branch g S m h := by
  have hs := deleted_support hr hi
  have hq (q : ℕ) (hq : q ∈ Q) (he : g.allow q) :
      ∀ u ∈ I, jacobiSym (u:ℤ) q = 1 :=
    fun _ hu => neighbors_all H hr (hg q hq he) (hi hu)
  refine ⟨modulus I,deleted_size H hn hr hi,⟨b.atPrime (modulus I),?_,?_⟩,
    fun p hp => (hc p hp).conditions.localData (H.basic.restrict hs) hne
      (hc p hp).free (hc p hp).odd b,
    fun q h e => source_split H hs h (hq q h e)⟩
  · exact fun q h e => b.ne (H.basic _ h).1 (product_symbol (hq q h e))
  · intro q h e
    rw [Int.cast_natCast]
    exact b.sq _ _ (H.basic _ h).1 (product_symbol (hq q h e))

#print axioms onDeleted
end
end FourSelmer.NormGrid
