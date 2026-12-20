module

public import CasselsRelations.Local
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The two twisted models in Section 1, with the same parameters
as the finite certificates. The sign of N disappears after squaring. -/
namespace CasselsRelations.Arith
open WeierstrassCurve
noncomputable section

def model (a b : ℚ) : WeierstrassCurve ℚ := ⟨0,a,0,b,0⟩

theorem discriminant (a b : ℚ) : (model a b).Δ = 16*b^2*(a^2-4*b) := by
  simp only [model,Δ,b₂,b₄,b₆,b₈]
  ring

theorem smooth {a b : ℚ} (hb : b ≠ 0) (ha : a^2-4*b ≠ 0) :
    (model a b).IsElliptic := by
  constructor
  rw [discriminant,isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) ha

def partner (a b : ℚ) := model (-2*a) (a^2-4*b)

theorem partner_smooth {a b : ℚ} (hb : b ≠ 0) (ha : a^2-4*b ≠ 0) :
    (partner a b).IsElliptic := by
  apply smooth ha
  rw [show (-2*a)^2-4*(a^2-4*b) = 16*b by ring]
  exact mul_ne_zero (by norm_num) hb

variable (r : Row) (D : ℕ)
def coeffA : ℚ := r.a * (D : ℚ)
def coeffB : ℚ := 5 * (r.W : ℚ)^4 * D^2
def coeffT : ℚ := 5 * (4 * (r.N.natAbs : ℚ))^2 * D^2

def source := model (coeffA r D) (coeffB r D)
def target := model (-2 * coeffA r D) (coeffT r D)

theorem norm_relation : coeffA r D ^ 2 - 4 * coeffB r D = coeffT r D := by
  have hn : (r.N.natAbs : ℚ)^2 = (r.N : ℚ)^2 := by
    have e := congrArg (fun v : ℤ => (v : ℚ))
      (show (r.N.natAbs : ℤ)^2 = r.N^2 by rw [Int.natCast_natAbs,sq_abs])
    simp only [Int.cast_pow,Int.cast_natCast] at e
    exact e
  rw [coeffT,mul_pow,hn]
  simp only [coeffA,coeffB,Row.N,Row.a,Row.A,Row.B,Row.W]
  push_cast
  ring

theorem target_eq : target r D = partner (coeffA r D) (coeffB r D) := by
  rw [partner,norm_relation]
  rfl

theorem source_delta : (source r D).Δ = 16 * (coeffB r D)^2 * coeffT r D := by
  rw [source,discriminant,norm_relation]

theorem target_delta : (target r D).Δ = 256 * (coeffT r D)^2 * coeffB r D := by
  rw [target,discriminant,← norm_relation]
  ring

structure Good (r : Row) (D : ℕ) : Prop where
  d : 0 < D
  w : r.W.natAbs ≠ 0
  n : r.N.natAbs ≠ 0

variable {r D}
theorem good_certified {d : ℕ} (h : Certified r d) (pos : 0 < D) : Good r D :=
  ⟨pos,h.w_ne,h.n_ne⟩

theorem Good.nonzero (h : Good r D) : coeffB r D ≠ 0 ∧ coeffA r D ^ 2 - 4 * coeffB r D ≠ 0 := by
  have w : (r.W : ℚ) ≠ 0 := by exact_mod_cast (Int.natAbs_ne_zero.mp h.w)
  have n := h.n
  have d := h.d
  rw [norm_relation]
  unfold coeffB coeffT
  constructor <;> exact ne_of_gt (by positivity)

theorem Good.elliptic (h : Good r D) : (source r D).IsElliptic ∧ (target r D).IsElliptic := by
  rw [target_eq]
  exact ⟨smooth h.nonzero.1 h.nonzero.2,partner_smooth h.nonzero.1 h.nonzero.2⟩

end
end CasselsRelations.Arith
