import SievePool

/-! Ordered tuples with all mutual symbols positive, and the expected count. -/

open Finset
namespace FourSelmer

def Edge (p q : ℕ) := jacobiSym (q : ℤ) p = 1

/-- Lists give the ordered count, including a single empty tuple at depth zero. -/
def tuples : ℕ → Finset ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | i+1, Q => Q.biUnion fun q => (tuples i (neighbors Q q)).image (List.cons q)

theorem mem_tuples (i : ℕ) (Q : Finset ℕ) (l : List ℕ) :
    l ∈ tuples i Q ↔ l.length = i ∧ (∀ q ∈ l, q ∈ Q) ∧ l.Pairwise Edge := by
  induction i generalizing Q l with
  | zero =>
    cases l <;> simp [tuples]
  | succ i ih =>
    cases l with
    | nil => simp [tuples]
    | cons q l =>
      simp only [tuples, mem_biUnion, mem_image, List.cons.injEq, List.length_cons,
        Nat.succ.injEq, List.pairwise_cons, List.mem_cons]
      constructor
      · rintro ⟨p,hp,t,ht,rfl,rfl⟩
        obtain ⟨hlen,hmem,hpair⟩ := (ih _ _).mp ht
        refine ⟨hlen,?_,fun r hr => (mem_filter.mp (hmem r hr)).2,hpair⟩
        rintro r (rfl|hr)
        · exact hp
        · exact (mem_filter.mp (hmem r hr)).1
      · rintro ⟨hlen,hmem,hpair,htail⟩
        refine ⟨q,hmem _ (Or.inl rfl),l,(ih _ _).mpr ⟨hlen,?_,htail⟩,rfl,rfl⟩
        exact fun r hr => mem_filter.mpr ⟨hmem _ (Or.inr hr),hpair _ hr⟩

theorem pairwise_distinct {Z i : ℕ} {Q : Finset ℕ} {l : List ℕ}
    (hq : Pool Z Q) (hl : l ∈ tuples i Q) : l.Nodup := by
  obtain ⟨_,hm,hp⟩ := (mem_tuples _ _ _).mp hl
  have hne : l.Pairwise (· ≠ ·) := by
    apply List.Pairwise.imp_of_mem _ hp
    intro m n h _ hedge he
    subst n
    have hprime := (hq m (hm m h)).1
    have hzero := (jacobiSym.eq_zero_iff (a := (m : ℤ)) (b := m)).mpr
      ⟨hprime.ne_zero, by simpa [Int.gcd_eq_natAbs] using hprime.ne_one⟩
    exact zero_ne_one (hzero.symm.trans hedge)
  exact hne

noncomputable def count (i : ℕ) (Q : Finset ℕ) : ℝ := (tuples i Q).card

theorem count_mono (i : ℕ) {Q S : Finset ℕ} (h : S ⊆ Q) :
    count i S ≤ count i Q := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  obtain ⟨hlen,hm,hp⟩ := (mem_tuples _ _ _).mp hl
  exact (mem_tuples _ _ _).mpr ⟨hlen,fun q hq => h (hm q hq),hp⟩

theorem count_succ (i : ℕ) (Q : Finset ℕ) :
    count (i+1) Q = ∑ q ∈ Q, count i (neighbors Q q) := by
  unfold count
  rw [tuples, card_biUnion, Nat.cast_sum]
  · refine sum_congr rfl fun q _ => ?_
    rw [card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
  · intro q _ r _ h
    apply disjoint_left.mpr
    intro l hq hr
    obtain ⟨u,_,hu⟩ := mem_image.mp hq
    obtain ⟨v,_,hv⟩ := mem_image.mp hr
    exact h (List.cons.inj (hu.trans hv.symm)).1

noncomputable def model (i : ℕ) (s : ℝ) := (1/2 : ℝ) ^ (i.choose 2) * s ^ i

theorem model_nonneg (i : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ model i s := by
  unfold model
  positivity

theorem model_mono (i : ℕ) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    model i s ≤ model i t :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h i) (by positivity)

theorem model_scale (i : ℕ) (c s : ℝ) : model i (c*s) = c^i * model i s := by
  unfold model
  rw [mul_pow]
  ring

theorem model_succ (i : ℕ) (s : ℝ) : model (i+1) s = s * model i (s/2) := by
  unfold model
  rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add, pow_succ, div_eq_mul_one_div s 2,
    mul_pow]
  ring

#print axioms mem_tuples
#print axioms pairwise_distinct
#print axioms count_succ
end FourSelmer
