module

public import CasselsRelations.Local

@[expose] public section

/-! An explicit left inverse modulo the all-ones vector. A selection is a
finite set of indices. Its tag is additive on multiplication of nonzero
integers, and vanishes on squares. No rank computation is trusted. -/
namespace CasselsRelations

abbrev F := ZMod 2
abbrev Index (rs : List Row) := Fin rs.length

def bit (j x : ℕ) : F := if x.testBit j then 1 else 0
theorem bit_xor (j x y : ℕ) : bit j (x ^^^ y) = bit j x + bit j y := by
  unfold bit
  rw [Nat.testBit_xor]
  cases x.testBit j <;> cases y.testBit j <;> decide

def digit (tag : ℕ → ℕ) (j m : ℕ) : F :=
  (m.primeFactorsList.map (fun p => bit j (tag p))).sum

theorem digit_mul (tag : ℕ → ℕ) (j : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    digit tag j (m*n) = digit tag j m + digit tag j n := by
  unfold digit
  rw [((Nat.perm_primeFactorsList_mul hm hn).map _).sum_eq, List.map_append, List.sum_append]

theorem digit_prod {ι : Type*} (tag : ℕ → ℕ) (j : ℕ) (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i, f i ≠ 0) :
    digit tag j (∏ i ∈ s, f i) = ∑ i ∈ s, digit tag j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [digit]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, digit_mul _ _ (hf i)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)), ih, Finset.sum_insert hi]

theorem twice (x : F) : x + x = 0 := by
  have : (1 : F) + 1 = 0 := by decide
  simpa only [add_mul, one_mul] using (congrArg (fun z : F => z*x) this).trans (zero_mul _)

theorem digit_square (tag : ℕ → ℕ) (j : ℕ) {z : ℤ} (sq : IsSquare (z : ℚ)) :
    digit tag j z.natAbs = 0 := by
  obtain ⟨u,rfl⟩ := Rat.isSquare_intCast_iff.mp sq
  by_cases hu : u.natAbs = 0
  · simp [Int.natAbs_mul, hu, digit]
  rw [Int.natAbs_mul, digit_mul _ _ hu hu, twice]

theorem encode_bit (tag : ℕ → ℕ) (j : ℕ) (ps : List ℕ) :
    bit j (encode tag ps) = (ps.map (fun p => bit j (tag p))).sum := by
  induction ps with
  | nil => simp [bit,encode]
  | cons p ps ih =>
    change bit j (tag p ^^^ encode tag ps) = _
    rw [bit_xor, ih, List.map_cons, List.sum_cons]

theorem decode {tag : ℕ → ℕ} {par n : ℕ} (rs : List Row) (k : ℕ)
    (h : tagsOK tag par n rs k) (i : Index rs) :
    par ^^^ encode tag (rs.get i).nf = target n (k+i.val) := by
  induction rs generalizing k with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    simp only [tagsOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases i with ⟨_ | i,hi⟩
    · exact h.1
    · have hi' : i < rs.length := by simpa using hi
      rw [show k + i.succ = k+1+i by omega]
      exact ih (k+1) h.2 ⟨i,hi'⟩

theorem target_bit {n : ℕ} (o j i : Fin n) (ho : o.val = 0) (hj : j ≠ o) :
    bit j.val (target n i.val) =
    (if i = o then 1 else 0) + (if i = j then 1 else 0) := by
  by_cases hi : i = o
  · subst i
    have hj' : j.val ≠ 0 := by simpa [Fin.ext_iff,ho] using hj
    simp only [target, ho, ite_true, bit, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have ht : Nat.testBit 1 j.val = false := Nat.testBit_lt_two_pow
      (Nat.one_lt_two_pow (by omega))
    simp [ht, j.isLt, Ne.symm hj]
  · have hi' : i.val ≠ 0 := by simpa [Fin.ext_iff,ho] using hi
    simp [bit, target, hi', Nat.testBit_two_pow, hi, ← Fin.ext_iff]

def EvenNorm (rs : List Row) (s : Finset (Index rs)) : Prop :=
  Even s.card ∧ IsSquare (∏ i ∈ s, ((rs.get i).N : ℚ))

/-- Each bit comparison is the sum of a parity multiple and a combination
of ordinary prime-valuation rows, with multiplicities. -/
theorem unique_norm {rs : List Row} {d : ℕ} {tag : ℕ → ℕ} {par : ℕ}
    (good : ∀ r ∈ rs, Certified r d) (tags : tagsOK tag par rs.length rs 0)
    {s : Finset (Index rs)} (hs : EvenNorm rs s) : s = ∅ ∨ s = Finset.univ := by
  by_cases h : rs.length = 0
  · left
    ext i
    have := i.isLt
    omega
  let o : Index rs := ⟨0,by omega⟩
  have hc (i : Index rs) := good (rs.get i) (rs.get_mem i)
  have agree (j : Index rs) : o ∈ s ↔ j ∈ s := by
    by_cases hj : j = o
    · subst j; rfl
    have col (i : Index rs) :
        (if i = o then (1:F) else 0) + (if i = j then 1 else 0) =
        bit j.val par + digit tag j.val (rs.get i).N.natAbs := by
      rw [← target_bit o j i rfl hj, ← Nat.zero_add i.val, ← decode rs 0 tags i,
        bit_xor, encode_bit, ((hc i).n_fac.map _).sum_eq]
      rfl
    have hz : IsSquare ((↑(∏ i ∈ s, (rs.get i).N)) : ℚ) := by
      rw [Int.cast_prod]; exact hs.2
    have hd := digit_square tag j.val hz
    rw [Int.natAbs_prod, digit_prod tag j.val s _ (fun i => (hc i).n_ne)] at hd
    have he := Finset.sum_congr (s₁ := s) rfl (fun i _ => col i)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      Finset.sum_add_distrib, hd, Finset.sum_const, nsmul_eq_mul,
      ZMod.natCast_eq_zero_iff_even.mpr hs.1, zero_mul,add_zero] at he
    by_cases a : o ∈ s <;> by_cases b : j ∈ s <;> simp [a,b] at he ⊢
  by_cases ho : o ∈ s
  · right; exact Finset.eq_univ_of_forall (fun i => (agree i).mp ho)
  · left; exact Finset.eq_empty_of_forall_notMem (fun i hi => ho ((agree i).mpr hi))

end CasselsRelations
