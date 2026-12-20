module

public import Mathlib.Data.Nat.Factors
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Executable predicates. The two factor lists below are witnesses, not assumptions.
We work with integers even for the quadratic-field multiplication. -/
namespace CasselsRelations

structure Row where
  x : ℤ
  y : ℤ
  nf : List ℕ
  wf : List ℕ

namespace Row
def A (r : Row) := r.x*r.x - 5*r.x*r.y + 5*r.y*r.y
def B (r : Row) := r.x*r.y
def N (r : Row) := r.A*r.A - 5*r.B*r.B
def W (r : Row) := r.x*r.x - 5*r.y*r.y
def a (r : Row) := 10*(r.A*r.A + 2*r.A*r.B + 5*r.B*r.B)
end Row

def smallPrime (p : ℕ) : Bool :=
  5 < p && p < 71 * 71 && (List.range 71).all (fun k => k < 2 || p ≤ k || p % k != 0)

def euler (t : ℤ) (p : ℕ) : Bool :=
  ((t % (p:ℤ)).toNat ^ (p / 2)) % p == p - 1

def Row.valid (r : Row) (d : ℕ) : Bool :=
  r.x.natAbs.gcd r.y.natAbs == 1 && r.x.natAbs.gcd 10 == 1 && r.y % 2 == 0 &&
  r.N.natAbs == r.nf.prod && r.W.natAbs == r.wf.prod &&
  r.nf.all (fun p => smallPrime p && euler (-2*r.a*d) p) &&
  r.wf.all (fun p => smallPrime p && euler (r.a*d) p)

def mask (l : List ℕ) : ℕ := l.foldr (fun p z => 2^p ||| z) 0
def Row.support (r : Row) := mask (r.nf ++ r.wf)

def encode (tag : ℕ → ℕ) (ps : List ℕ) : ℕ :=
  ps.foldr (fun p z => tag p ^^^ z) 0

/-- Column i>0 is a unit bit. Column 0 has every bit j with 0<j<n.
The zeroth bit is immaterial. -/
def target (n i : ℕ) := if i = 0 then (2^n - 1) ^^^ 1 else 2^i

def tagsOK (tag : ℕ → ℕ) (par n : ℕ) : List Row → ℕ → Bool
  | [], _ => true
  | r :: rs, i => ((par ^^^ encode tag r.nf) == target n i) && tagsOK tag par n rs (i+1)

/-- Product of the Z_i in the coordinates 1,√5. -/
def zprod : List Row → ℤ × ℤ
  | [] => (1,0)
  | r :: rs =>
    let z := zprod rs
    (r.A*z.1 + 5*r.B*z.2, r.B*z.1 + r.A*z.2)

def squares (rs : List Row) (u v w t : ℤ) : Bool :=
  (rs.map Row.N).prod == u*u &&
  zprod rs == (v*v + 5*w*w, 2*v*w) &&
  (rs.map (fun r => r.W.natAbs)).prod == (t*t).natAbs

def counts (rs : List Row) : ℕ × ℕ × ℕ :=
  let n := (rs.flatMap Row.nf).eraseDups
  let w := (rs.flatMap Row.wf).eraseDups
  (n.length,w.length,(n.filter (fun p => w.contains p)).length)

end CasselsRelations
