import LCIff
import LCGood
import LCCollision

/-! The two divisor axes are carried into one another by reversing
the shifts. For existence on the first axis it is enough at each
prime to use infinity, the middle root, or a unit-class argument. -/
open FourSelmer.Place.Cover
noncomputable section
namespace FourSelmer.Family
variable {K : Type*} [Field K] {U V A : K}

def reverse (s : Sol (-V) (-U) A 1 A) : Sol U V A A 1 where
  x := s.x
  y := s.z
  z := s.y
  t := s.t
  left := by linear_combination -s.right
  right := by linear_combination -s.left
  proper x y z t := s.proper x z y t

lemma square_axis (U V : K) (ha : A ≠ 0) (hs : IsSquare A) :
    Nonempty (Sol U V A 1 A) := by
  obtain ⟨x,hx⟩ := Residue.to_inverse ha hs
  exact ⟨infinity _ _ hx (y:=1) (by simp) hx⟩

lemma root_axis (ha : A ≠ 0) (hu : IsSquare (-U/A)) (hw : IsSquare (-(U+V)/A)) :
    Nonempty (Sol U V A 1 A) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨z,hz⟩ := hw
  refine ⟨affine (u:=-U) (x:=x) (y:=0) (z:=z) ?_ (by ring) ?_⟩
  · rw [sq,←hx,mul_div_cancel₀ _ ha]
  · rw [sq,←hz,mul_div_cancel₀ _ ha]; ring

namespace Residue
variable {a u v : ℤ}

def Admits (a u v : ℤ) (p : ℕ) [Fact p.Prime] : Prop :=
    IsSquare (a:ℚ_[p]) ∨
    (IsSquare (-(u:ℚ_[p])/a) ∧ IsSquare (-((u:ℚ_[p])+v)/a)) ∨
    (p ≠ 2 ∧ (a:ZMod p) ≠ 0 ∧ (u:ZMod p) ≠ 0 ∧ (u:ZMod p)+v ≠ 0)

theorem from_admits (ha : 0 < a) (H : ∀ p, ∀ [Fact p.Prime], Admits a u v p) :
    Everywhere u v a 1 a := by
  constructor
  · push_cast
    have h : (0:ℝ) < a := by exact_mod_cast ha
    exact square_axis _ _ h.ne' ⟨_,(Real.mul_self_sqrt h.le).symm⟩
  · intro p _
    push_cast
    have h : (a:ℚ_[p]) ≠ 0 := by exact_mod_cast ha.ne'
    rcases H p with e|⟨e,f⟩|⟨hp,A,U,S⟩
    · exact square_axis _ _ h e
    · exact root_axis h e f
    by_cases V : (v:ZMod p) = 0
    · exact right_collision hp A U V
    simpa only [Int.cast_one] using
      good hp U V S A (b:=1) (by simp) A (by rw [Int.cast_one,mul_one]; exact ⟨_,rfl⟩)

theorem from_admits_rev (ha : 0 < a) (H : ∀ p, ∀ [Fact p.Prime], Admits a (-v) (-u) p) :
    Everywhere u v a a 1 := by
  obtain ⟨⟨s⟩,t⟩ := from_admits ha H
  constructor
  · push_cast at s ⊢
    exact ⟨reverse s⟩
  · intro p _
    obtain ⟨r⟩ := t p
    push_cast at r ⊢
    exact ⟨reverse r⟩

#print axioms from_admits
#print axioms from_admits_rev
end Residue
end FourSelmer.Family
