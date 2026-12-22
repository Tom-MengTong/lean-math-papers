import LCAxes
import MXNeed

/-! A supply of honest Selmer classes before any coprimality,
spanning, greedy selection, or restriction on the two applications.
This proves the occurrence clause of (L) in the whole affine family. -/
open Finset FourSelmer.Place FourSelmer.NormGrid FourSelmer.Replace FourSelmer.Chart
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {h n p : ℕ} {Q P B : Finset ℕ} {l k : ℤ} {F X : ℝ} {m : List ℕ}
    {S : Finset ℕ × Finset ℕ}

theorem Links.realize (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool)
    (D : Links (primes m S.1) (primes m S.2) l k p m)
    (H : Pool8 h Q) (hm : m ∈ tuples n Q) (s : RowSize l k p (twist m))
    [(model ν l k p (twist m)).IsElliptic] :
    ∃ x : Two (model ν l k p (twist m)) τ σ, ProductClass (2*twist m*leftShift ν l p)
      (2*twist m*rightShift ν l k p) m S x := by
  have ha : (modulus (primes m S.1):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((H.in_tuple hm).restrict D.iw).sqfree.ne_zero
  have hb : (modulus (primes m S.2):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((H.in_tuple hm).restrict D.iy).sqfree.ne_zero
  obtain ⟨hd,hp,hr⟩ := s.shifts ν
  obtain ⟨W,Y⟩ := D.axes H hm s.pos ν
  obtain ⟨x,hx⟩ := of_everywhere τ σ hd hp hr (s.sum ν) ha one_ne_zero ha
    (by rw [mul_one]; exact ⟨_,rfl⟩) W
  obtain ⟨y,hy⟩ := of_everywhere τ σ hd hp hr (s.sum ν) hb hb one_ne_zero
    (by rw [mul_one]; exact ⟨_,rfl⟩) Y
  refine ⟨x+y,?_⟩
  have g := hx.plus hy
  rw [one_mul,mul_one] at g
  exact g

theorem all_axes (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    (u : Supported B l k F X) [NeZero (8 * ∏ b ∈ B, b)]
    (hM : 8 * ∏ b ∈ B, b ≤ h)
    (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h)
    (z : Scope P Q l k h) (hm : m ∈ tuples n Q) (hp : p ∈ P)
    (s : RowSize l k p (twist m)) (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool)
    [(model ν l k p (twist m)).IsElliptic] : Occurs τ σ ν l k p m := by
  have hl : l ≠ 0 := fun e => s.lp (by rw [e]; exact dvd_zero _)
  intro S H
  exact (linked_row hb u hM e z hl hm hp H).realize τ σ ν z.pool hm s

theorem all_occurrences (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    (u : Supported B l k F X) [NeZero (8 * ∏ b ∈ B, b)]
    (hM : 8 * ∏ b ∈ B, b ≤ h)
    (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h)
    (z : Scope P Q l k h) (s : ∀ m ∈ tuples n Q, ∀ p ∈ P, RowSize l k p (twist m))
    (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) : Occurrences τ σ ν l k P Q n h :=
  fun _ _ i {_} => all_axes hb u hM e z i.1 i.2.1 (s _ i.1 _ i.2.1) τ σ ν

#print axioms all_axes
#print axioms all_occurrences
end FourSelmer.Pick
