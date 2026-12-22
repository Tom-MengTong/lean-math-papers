import PYLocal

/-! If opposite signs with equal old squareclasses have opposite
parities, each residue cell is monochromatic. All cells are inhabited.
These are finite statements, independent of any distribution theorem. -/
noncomputable section
open Finset FourSelmer.Change FourSelmer.Sieve FourSelmer.Walk
namespace FourSelmer.Reflection

def OldSame (B : ℕ) (d e : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ∣ B → IsSquare ((d:ℚ_[p])*e)

def Reverses (B : ℕ) (g : ℤ → Path) : Prop :=
  ∀ m n, Squarefree m → Squarefree n → 0 < m → n < 0 → OldSame B m n →
    (g m 0:ZMod 2) ≠ (g n 0:ZMod 2)

def bit (g : ℤ → Path) (m : ℤ) := decide ((g m 0 : ZMod 2) ≠ 0)
def member (B : ℕ) (i : Index) (x : ℕ) := x ∈ cluster B i x

variable {B : ℕ} {g : ℤ → Path} {s : Bool} {d n x y : ℕ}

lemma opposite (L : Level B) (r : Reverses B g)
    (i : d ∈ B.divisors) (t : n ∈ arena B)
    (u : member B (true,d,key B n) x) (v : member B (false,d,key B (4*B-n)) y) :
    bit g (value (row (true,d,key B n) x)) ≠
    bit g (value (row (false,d,key B (4*B-n)) y)) := by
  let G := (true,d,key B n)
  let H := (false,d,key B (4*B-n))
  have z : G ∈ cells B :=
    index_mem.mpr ⟨Nat.mem_divisors.mp i,label_hit L (arena_info L t).1⟩
  have w : H ∈ cells B :=
    index_mem.mpr ⟨Nat.mem_divisors.mp i,label_hit L (arena_info L (reflect L t)).1⟩
  have pd : 0 < d := row_pos z
  have hx := cluster_mem.mp u
  have hy := cluster_mem.mp v
  have h : OldSame B (value (row G x)) (value (row H y)) := by
    intro p hp e
    have q := (IsSquare.sq (d:ℚ_[p])).mul (old_tail L t hx.2.2 hy.2.2 p e)
    simpa only [G,H,value,row,a,ite_true,Bool.false_eq_true,ite_false,Int.cast_natCast,
      Int.cast_neg,Int.cast_mul,Nat.cast_mul,mul_neg,neg_mul,pow_two,
      mul_comm,mul_assoc,mul_left_comm] using q
  apply (by decide : ∀ a b : ZMod 2, a ≠ b → decide (a ≠ 0) ≠ decide (b ≠ 0))
  exact r _ _ (Character.free_row L z u) (Character.free_row L w v)
    (by simp [value,row,a,pd,hx.1.1]) (by simp [value,row,a,pd,hy.1.1]) h

theorem opposite_both (L : Level B) (r : Reverses B g)
    (i : d ∈ B.divisors) (t : n ∈ arena B)
    (u : member B (s,d,key B n) x) (v : member B (!s,d,key B (4*B-n)) y) :
    bit g (value (row (s,d,key B n) x)) ≠
    bit g (value (row (!s,d,key B (4*B-n)) y)) := by
  cases s with
  | true => exact opposite L r i t u v
  | false =>
    have a := opposite (g:=g) (y:=x) L r i (reflect L t) v
    rw [Nat.sub_sub_self (arena_info L t).2.2.le] at a
    exact (a u).symm

lemma inhabitants (L : Level B) {i : Index} (h : i ∈ cells B) :
    ∃ n, member B i n := by
  obtain ⟨k,w,t⟩ := mem_image.mp (index_mem.mp h).2
  obtain ⟨u,n,e,a⟩ := exists_sq_mul_squarefree k
  have g := (mem_filter.mp w).2
  rw [←e,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide : 0<2)] at g
  have z : key B n = units i := by rw [←key_square L g.1 n,e,t]
  exact ⟨n,cluster_mem.mpr ⟨⟨Nat.pos_of_ne_zero a.ne_zero,le_rfl⟩,a,g.2,z⟩⟩

#print axioms opposite_both
#print axioms inhabitants
end FourSelmer.Reflection
