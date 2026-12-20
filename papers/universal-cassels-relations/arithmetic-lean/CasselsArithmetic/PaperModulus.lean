module

public import CasselsArithmetic.PaperPrimitive

@[expose] public section
namespace CasselsRelations.Arith.Paper
open Primes Classical
noncomputable section
variable {I : Type} [Fintype I] (x y : I → ℤ) (d : ℕ)

def rows := fun i => row (x i) (y i)

def support : Finset ℕ :=
  Finset.univ.biUnion fun i =>
    ((row (x i) (y i)).W.natAbs * (row (x i) (y i)).N.natAbs).primeFactors

def modulus := 40 * ∏ p : ↥(support x y), p.val

structure Input : Prop where
  row_ok : ∀ i, Allowed (x i) (y i) d
  class40 : d ≡ 13 [MOD 40]
  unit : d.Coprime (modulus x y)

variable {x y d} (h : Input x y d)

include h in
theorem support_iff (p : ℕ) :
    p ∈ support x y ↔ p.Prime ∧ ∃ i, p ∣ (rows x y i).W.natAbs ∨ p ∣ (rows x y i).N.natAbs := by
  simp only [support,Finset.mem_biUnion,Finset.mem_univ,true_and,Nat.mem_primeFactors]
  constructor
  · rintro ⟨i,hp,q,_⟩
    exact ⟨hp,i,hp.dvd_mul.mp q⟩
  rintro ⟨hp,i,q⟩
  have v := certified (h.row_ok i)
  exact ⟨i,hp,hp.dvd_mul.mpr q,mul_ne_zero v.w_ne v.n_ne⟩

include h in
theorem primes (i : ↥(support x y)) : i.val.Prime ∧ 5 < i.val := by
  obtain ⟨hp,j,q⟩ := (support_iff h _).mp i.property
  exact ⟨hp,large (h.row_ok j) hp q⟩

def old : Old (↥(support x y)) where
  p := Subtype.val
  sys := by
    refine ⟨fun i _ => (primes h i).1,fun i _ => lt_trans (by decide) (primes h i).2,?_,
      Subtype.val_injective.injOn⟩
    intro i _
    have g := primes h i
    rw [show 40 = 2^3 * 5 by decide,Nat.coprime_mul_iff_right]
    exact ⟨(g.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide)
      (lt_trans (by decide) g.2))).pow_right _,g.1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) g.2)⟩
  d := d
  class40 := h.class40
  unit := h.unit

theorem old_eq : (old h).M = modulus x y := rfl

theorem modulus_eq (x y : I → ℤ) : modulus x y = 40 * ∏ p ∈ support x y, p :=
  congrArg (40 * ·) (Finset.prod_coe_sort (support x y) id)

end
end CasselsRelations.Arith.Paper
