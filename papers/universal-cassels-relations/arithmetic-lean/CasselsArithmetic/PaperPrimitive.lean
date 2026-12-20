module

public import CasselsRelations.Local
public import CasselsRelations.Split
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace CasselsRelations.Arith.Paper
open Primes Classical
noncomputable section
/-- One input row, without factor lists or size bounds. -/
def row (x y : ℤ) : Row :=
  let z : Row := ⟨x,y,[],[]⟩
  ⟨x,y,z.N.natAbs.primeFactorsList,z.W.natAbs.primeFactorsList⟩

structure Allowed (x y : ℤ) (d : ℕ) : Prop where
  primitive : Nat.Coprime x.natAbs y.natAbs
  unit10 : Nat.Coprime x.natAbs 10
  evenY : y % 2 = 0
  atN : ∀ p : ℕ, p.Prime → p ∣ (row x y).N.natAbs →
    ¬IsSquare ((-2*(row x y).a*d : ℤ) : ZMod p)
  atW : ∀ p : ℕ, p.Prime → p ∣ (row x y).W.natAbs →
    ¬IsSquare (((row x y).a*d : ℤ) : ZMod p)

variable {x y : ℤ} {d : ℕ}

theorem mod_three (h : Nat.Coprime x.natAbs y.natAbs) :
    ¬(3 ∣ (row x y).W.natAbs ∨ 3 ∣ (row x y).N.natAbs) := by
  have c (z : ℤ) : 3 ∣ z.natAbs ↔ (z : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs (a := (3:ℕ))]
    rfl
  have finite : ∀ v w : ZMod 3, v*v-5*w*w = 0 ∨
      (v*v-5*v*w+5*w*w)*(v*v-5*v*w+5*w*w)-5*(v*w)*(v*w) = 0 →
      v = 0 ∧ w = 0 := by decide
  rw [c,c]
  intro e
  simp only [Row.W,Row.N,Row.A,Row.B,row,Int.cast_sub,Int.cast_mul,Int.cast_add,
    Int.cast_ofNat] at e
  obtain ⟨a,b⟩ := finite _ _ e
  have u := Nat.dvd_gcd ((c x).mpr a) ((c y).mpr b)
  rw [h.gcd_eq_one] at u
  exact (by decide : ¬3 ∣ 1) u

theorem large (h : Allowed x y d) {p : ℕ} (hp : p.Prime)
    (a : p ∣ (row x y).W.natAbs ∨ p ∣ (row x y).N.natAbs) : 5 < p := by
  by_contra! z
  have nz : ((row x y).a:ZMod p) ≠ 0 := by
    intro t
    rcases a with w|n
    · exact h.atW p hp w (by rw [Int.cast_mul,t,zero_mul];exact ⟨0,by simp⟩)
    exact h.atN p hp n (by rw [Int.cast_mul,Int.cast_mul,t,mul_zero,zero_mul];exact ⟨0,by simp⟩)
  have two := hp.two_le
  interval_cases p
  · exact nz (by rw [Row.a,Int.cast_mul,Int.cast_ofNat,show (10:ZMod 2) = 0 by decide,zero_mul])
  · exact mod_three h.primitive a
  · exact (by decide : ¬ Nat.Prime 4) hp
  exact nz (by rw [Row.a,Int.cast_mul,Int.cast_ofNat,show (10:ZMod 5) = 0 by decide,zero_mul])

theorem certified (h : Allowed x y d) : Certified (row x y) d := by
  refine ⟨h.primitive,h.unit10,h.evenY,?_,?_,List.Perm.refl _,List.Perm.refl _,
    fun p hp a => ⟨large h hp (Or.inr a),h.atN p hp a⟩,
    fun p hp a => ⟨large h hp (Or.inl a),h.atW p hp a⟩⟩
  · intro e
    exact (by decide : ¬5 < 2) (large h Nat.prime_two (Or.inr (e ▸ dvd_zero _)))
  intro e
  exact (by decide : ¬5 < 2) (large h Nat.prime_two (Or.inl (e ▸ dvd_zero _)))

end
end CasselsRelations.Arith.Paper
