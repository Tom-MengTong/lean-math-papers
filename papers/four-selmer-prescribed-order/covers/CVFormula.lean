import CVFace

/-! Geometric input for split curves, written independently of the matrix
blocks. The second class has two equal positive entries q. The first
class and both rational points of tangency are arbitrary. -/
noncomputable section
namespace FourSelmer.Place.Cover

/-- The face opposite x is always used. This specifies the other face. -/
inductive Other where
  | y
  | z

namespace Other

def left : Other → ℚ → ℚ → ℚ
  | y,a,_ => a
  | z,_,b => b

def right : Other → ℚ → ℚ → ℚ
  | y,_,c => c
  | z,a,_ => a

def rhs : Other → ℚ → ℚ → ℚ
  | y,_,V => V
  | z,U,_ => U

def second : Other → ℚ → ℚ
  | y,q => q
  | z,_ => 1

def third : Other → ℚ → ℚ
  | y,_ => 1
  | z,q => q

variable {U V a b c : ℚ}

abbrev Face (i : Other) (U V a b c : ℚ) :=
  Line (i.left a b) (i.right a c) (i.rhs U V)

variable (i : Other) (L : Line b c (U+V)) (R : i.Face U V a b c)

def AtPrime (q p : ℕ) [Fact p.Prime] (v : ℂ) : Prop :=
  ∃ s : Sol (U:ℚ_[p]) V a b c,
    let l := L.eval s.y s.z s.t
    let r := match i with
      | y => R.eval s.x s.z s.t
      | z => R.eval s.y s.x s.t
    l ≠ 0 ∧ r ≠ 0 ∧ H p l q * H p r q = v

/-- Positive q kills the real factor. Finiteness of the product is
checked by the user of this formula, via the local computations. -/
def Formula (q : ℕ) (value : ℂ) : Prop :=
  ∀ f : ℕ → ℂ, f.HasFiniteMulSupport →
    (∀ p : ℕ, ¬p.Prime → f p = 1) →
    (∀ p : ℕ, ∀ [Fact p.Prime], i.AtPrime L R q p (f p)) →
    value = ∏ᶠ p : ℕ, f p

end Other
end FourSelmer.Place.Cover
