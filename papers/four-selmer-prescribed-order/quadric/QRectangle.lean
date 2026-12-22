import QuadTable

/-! An arbitrary diagonal equation in a rectangular prefix of the
integer cube. The coefficients need not be quotients of one another. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Arc
noncomputable section

abbrev Four (A : Type) := (A × A) × (A × A)
abbrev Vec4 (l : ℕ) := Four (ZMod l)

structure Form where
  c : ℤ
  A : ℤ
  d : ℤ
  B : ℤ
  b : ℤ
  P : ℕ
  D : ℕ

def initialBlock (P n : ℕ) : Finset ℤ := Ico (-(2*P):ℤ) (n-2*(P:ℤ))
def full (P : ℕ) : Four ℕ := ((4*P+1,4*P+1),(4*P+1,4*P+1))

def Fits (P : ℕ) (n : Four ℕ) : Prop :=
  (n.1.1 ≤ 4*P+1 ∧ n.1.2 ≤ 4*P+1) ∧ (n.2.1 ≤ 4*P+1 ∧ n.2.2 ≤ 4*P+1)

structure Rect extends Form where
  cuts : Four ℕ

namespace Rect
variable (G : Rect)
def value (x : Pt) :=
  (G.c*x.1.1^2-G.A*x.1.2^2) + (G.d*x.2.1^2-G.B*x.2.2^2)
def cube : Finset Pt :=
  (initialBlock G.P G.cuts.1.1 ×ˢ initialBlock G.P G.cuts.1.2) ×ˢ
  (initialBlock G.P G.cuts.2.1 ×ˢ initialBlock G.P G.cuts.2.2)
def T := G.cube.filter fun x => G.value x = G.b
def bad := (2*G.b*G.c*(-G.A)*G.d*(-G.B)).natAbs
def reg (R : ℕ) := Squarefree R ∧ R.Coprime G.bad
def good {R : ℕ} (u : Vec4 R) : Prop :=
  (G.c*u.1.1^2-G.A*u.1.2^2) + (G.d*u.2.1^2-G.B*u.2.2^2) = (G.b : ZMod R)
instance {R : ℕ} (s : Vec4 R) : Decidable (G.good s) := by unfold good; infer_instance

structure Size : Prop where
  big : 2 ≤ G.P
  fit : G.D ≤ G.P
  c : 1 ≤ G.c.natAbs ∧ G.c.natAbs ≤ G.D
  d : 1 ≤ G.d.natAbs ∧ G.d.natAbs ≤ G.D
  a : 1 ≤ G.A.natAbs ∧ G.A.natAbs ≤ G.D
  b : 1 ≤ G.B.natAbs ∧ G.B.natAbs ≤ G.D
  rhs : 0 < G.b.natAbs ∧ G.b.natAbs ≤ G.P^4
  sides : Fits G.P G.cuts
end Rect

theorem full_prefix (P : ℕ) : initialBlock P (4*P+1) = Quad.interval P := by
  ext z
  simp only [initialBlock,Quad.interval,mem_Ico,mem_Icc]
  omega

theorem full_box (q : Form) : (Rect.mk q (full q.P)).cube = Quad.cube q.P := by
  simp only [Rect.cube,full,full_prefix,Quad.cube]

#print axioms full_box
end
end FourSelmer.Arc
