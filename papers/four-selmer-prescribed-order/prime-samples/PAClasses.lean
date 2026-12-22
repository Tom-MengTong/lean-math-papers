import PAInterval

/-! A single reduced residue working for every center with the given
odd support. It can also be used as a subset of the fixed-gap sample. -/
open Finset
namespace FourSelmer.PrimeSample
noncomputable section

def modulus (B : Finset ℕ) := 8 * ∏ q ∈ B, q

def address (B : Finset ℕ) (c z : ℕ) : Prop :=
  z % 8 = c ∧ ∀ q ∈ B, jacobiSym (-2*z:ℤ) q = -1

variable {q c z p : ℕ} {B : Finset ℕ}

lemma prime_address (hp : q.Prime) (ho : Odd q) :
    ∃ u : ℕ, jacobiSym (-2*u:ℤ) q = -1 := by
  have : Fact q.Prime := ⟨hp⟩
  have hn : q ≠ 2 := by intro e; subst q; norm_num at ho
  obtain ⟨b,hb⟩ := FiniteField.exists_nonsquare (F:=ZMod q) (by rwa [ZMod.ringChar_zmod_n])
  have h2 : (-2:ZMod q) ≠ 0 := by
    have h := ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_two_right.mpr ho).symm).ne_zero
    simpa using h
  refine ⟨(b/(-2)).val,?_⟩
  rw [←jacobiSym.legendreSym.to_jacobiSym q,legendreSym.eq_neg_one_iff]
  push_cast
  rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ h2]
  exact hb

lemma jacobi_move (e : p ≡ z [MOD q]) :
    jacobiSym (-2*p:ℤ) q = jacobiSym (-2*z:ℤ) q :=
  jacobiSym.mod_left' ((Int.natCast_modEq_iff.mpr e).mul_left (-2))

lemma address.move (h : address B c z) (e : p ≡ z [MOD modulus B]) :
    address B c p := by
  refine ⟨Eq.trans (Nat.ModEq.of_dvd (dvd_mul_right 8 _) e : p % 8 = z % 8) h.1,?_⟩
  intro q hq
  have d : q ∣ modulus B := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun r => r) hq) _
  exact (jacobi_move (Nat.ModEq.of_dvd d e)).trans (h.2 _ hq)

lemma address.unit (h : address B c z) (hc : c = 3 ∨ c = 5)
    (hb : ∀ r ∈ B, Nat.Prime r ∧ Odd r) :
    IsUnit (z : ZMod (modulus B)) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  have ho : Odd z := Nat.odd_iff.mpr (by have := h.1; omega)
  refine Nat.Coprime.mul_right ((Nat.coprime_two_right.mpr ho).pow_right 3) ?_
  apply Nat.Coprime.prod_right
  intro q hq
  have : Fact q.Prime := ⟨(hb q hq).1⟩
  have e := h.2 _ hq
  rw [←jacobiSym.legendreSym.to_jacobiSym q,legendreSym.eq_neg_one_iff] at e
  apply (ZMod.isUnit_iff_coprime _ _).mp
  apply isUnit_iff_ne_zero.mpr
  intro u
  apply e
  push_cast
  rw [u,mul_zero]
  exact IsSquare.zero

lemma address_exists (hb : ∀ r ∈ B, Nat.Prime r ∧ Odd r) (hc : c = 3 ∨ c = 5) :
    ∃ z : ℕ, address B c z := by
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨c,Nat.mod_eq_of_lt (by omega),by simp⟩
  | @insert q B hq ih =>
    have h : ∀ r ∈ B, Nat.Prime r ∧ Odd r := fun r e => hb r (mem_insert_of_mem e)
    obtain ⟨z,hz⟩ := ih h
    obtain ⟨hp,ho⟩ := hb q (mem_insert_self _ _)
    obtain ⟨v,hv⟩ := prime_address hp ho
    have co : q.Coprime (modulus B) := by
      refine Nat.Coprime.mul_right ((Nat.coprime_two_right.mpr ho).pow_right 3) ?_
      apply Nat.Coprime.prod_right
      intro r hr
      apply hp.coprime_iff_not_dvd.mpr
      intro d
      rcases (Nat.dvd_prime (h _ hr).1).mp d with e|e
      · exact hp.ne_one e
      · exact hq (e.symm ▸ hr)
    obtain ⟨u,hu,he⟩ := Nat.chineseRemainder co v z
    have e := hz.move he
    refine ⟨u,e.1,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|h'
    · exact (jacobi_move hu).trans hv
    exact e.2 r h'

#print axioms address_exists
#print axioms address.unit
end
end FourSelmer.PrimeSample
