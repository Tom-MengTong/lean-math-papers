module

public import CasselsRelations.Split
import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Diagonal factors in the split-prime matrix. Read √5 in the residue
field. Both roots give the same bit since the norm of 10+2√5 is 80. -/
namespace CasselsRelations.Primes
open Finset

theorem five (p : ℕ) (pr : p.Prime) (hp : 5 < p) :
    nb p 5 = nb 5 p := by
  rw [reciprocity (by decide : Nat.Prime 5) pr (by decide) (by omega) hp.ne]
  simp [eps]

theorem inert5 (p : ℕ) (pr : p.Prime) (hp : 5 < p)
    (h : p ≡ 2 [MOD 5] ∨ p ≡ 3 [MOD 5]) : nb p 5 = 1 := by
  rw [five p pr hp]
  rcases h with h|h <;> rw [nb_congr h,nb_one] <;> decide

def Root (p g : ℕ) := (g : ZMod p)^2 = 5

theorem root_exists {p : ℕ} (pr : p.Prime) (hp : 5 < p) (h : p % 5 = 1) :
    ∃ g, Root p g := by
  let _ : Fact p.Prime := ⟨pr⟩
  have hz : nb p 5 = 0 := by
    rw [five p pr hp,nb_congr (show p ≡ 1 [MOD 5] from h),nb_zero]
    simp
  obtain ⟨x,hx⟩ := nb_zero.mp hz
  exact ⟨x.val,by simpa [Root,sq] using hx.symm⟩

theorem factor_unit {p g : ℕ} (pr : p.Prime) (hp : 5 < p) (h : Root p g) :
    p.Coprime (10 + 2*g) := by
  let _ : Fact p.Prime := ⟨pr⟩
  have hu : p.Coprime 80 := by
    have hu2 := (Nat.coprime_primes pr (by decide : Nat.Prime 2)).mpr (by omega)
    have hu5 := (Nat.coprime_primes pr (by decide : Nat.Prime 5)).mpr (by omega)
    exact (hu2.pow_right 4).mul_right hu5
  have hn : (80 : ZMod p) ≠ 0 := by simpa using nz pr hu
  apply pr.coprime_iff_not_dvd.mpr
  intro d
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at z
  unfold Root at h
  apply hn
  calc
    _ = (10 + 2*(g : ZMod p))*(10 - 2*g) := by linear_combination 4*h
    _ = 0 := by rw [z,zero_mul]

theorem factor_bit {p g f : ℕ} (pr : p.Prime) (hp : 5 < p) (hg : Root p g)
    (hf : Root p f) : nb p (10+2*g) = nb p (10+2*f) := by
  let _ : Fact p.Prime := ⟨pr⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hg.trans hf.symm) with h|h
  · apply nb_congr
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [h]
  have e : (10+2*g)*(10+2*f) ≡ 80 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [h]
    unfold Root at hf
    linear_combination -4*hf
  have u : nb p 80 = 0 := by
    apply nb_zero.mpr
    refine ⟨4*(g : ZMod p),?_⟩
    push_cast
    unfold Root at hg
    linear_combination -16*hg
  have same := (nb_congr e).trans u
  rw [nb_mul pr (factor_unit pr hp hg) (factor_unit pr hp hf)] at same
  exact add_right_cancel (same.trans (twice _).symm)

variable {J : Type} [Fintype J]
def diag (D p g : ℕ) := D / p * (10 + 2*g)

theorem stripped {m : ℕ} {q : J → ℕ} (s : System m univ q) (i : J) :
    (q i).Coprime ((∏ j, q j) / q i) := by
  classical
  have hx := Nat.eq_div_of_mul_eq_left (s.prime i (mem_univ _)).ne_zero
    (univ.prod_erase_mul q (mem_univ i))
  rw [← hx]
  apply Nat.Coprime.prod_right
  intro j hj
  exact (Nat.coprime_primes (s.prime i (mem_univ _)) (s.prime j (mem_univ _))).mpr
    fun eq => (mem_erase.mp hj).1 (s.inj (mem_univ _) (mem_univ _) eq).symm

theorem diag_mul {D p : ℕ} (pd : p ∣ D) (l g : ℕ) :
    diag (D*l) p g = diag D p g * l := by
  rw [diag,diag,mul_comm D l, Nat.mul_div_assoc l pd]
  ac_rfl

end CasselsRelations.Primes
