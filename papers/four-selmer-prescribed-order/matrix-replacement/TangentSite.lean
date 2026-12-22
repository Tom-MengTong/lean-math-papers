import PointReduce
import InertNorm

/-! Evaluation at a common local point of two norm conics. Signs of
nonzero tangent values do not depend on the common projective scale. -/
open FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {A p q : ℕ} (a c : Point A)

structure Site (a c : Point A) (p : ℕ) [Fact p.Prime] where
  u : ℚ_[p]
  v : ℚ_[p]
  w : ℚ_[p]
  t : ℚ_[p]
  left : u^2 - A*v^2 = a.N*t^2
  right : u^2 - A*w^2 = c.N*t^2
  left_nz : a.tangent u v t ≠ 0
  right_nz : c.tangent u w t ≠ 0

namespace Site
variable {a c} [Fact p.Prime] (s : Site a c p)

def symbol (b : ℕ) := H p (a.tangent s.u s.v s.t) b * H p (c.tangent s.u s.w s.t) b

theorem scaled (ht : s.t ≠ 0) (hb : q ≠ 0) :
    ∃ z : Site a c p, z.t = 1 ∧ z.symbol q = s.symbol q := by
  have eq (d : Point A) (v : ℚ_[p]) :
      d.tangent (s.u/s.t) (v/s.t) 1 = d.tangent s.u v s.t / s.t := by
    unfold Point.tangent; field_simp
  have sol (d : Point A) (v : ℚ_[p]) (h : s.u^2 - A*v^2 = d.N*s.t^2) :
      (s.u/s.t)^2 - A*(v/s.t)^2 = d.N*(1:ℚ_[p])^2 := by
    rw [div_pow,div_pow,one_pow,mul_one]; field_simp; linear_combination h
  refine ⟨⟨s.u/s.t,s.v/s.t,s.w/s.t,1,sol a _ s.left,sol c _ s.right,
    by rw [eq]; exact div_ne_zero s.left_nz ht,by rw [eq]; exact div_ne_zero s.right_nz ht⟩,
    rfl,?_⟩
  have hq : (q:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hb
  simp only [symbol,eq,H_div _ ht hq]
  rw [mul_mul_mul_comm,H_self ht hq,mul_one]

theorem inert (hp : p ≠ 2) (ns : ¬IsSquare (A:ZMod p)) (hu : ¬ p ∣ q) :
    s.symbol q = 1 := by
  have hs : s.t ≠ 0 := by
    intro ht
    have hl := s.left
    rw [ht,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hl
    have h := inert_size ns s.u s.v
    rw [hl,norm_zero] at h
    have h1 := (le_max_left _ _).trans h.ge
    have h2 := (le_max_right _ _).trans h.ge
    have hu : s.u = 0 := norm_eq_zero.mp (by nlinarith)
    have hv : s.v = 0 := norm_eq_zero.mp (by nlinarith)
    exact s.left_nz (by simp [Point.tangent,hu,hv,ht])
  obtain ⟨z,hz,he⟩ := s.scaled (q:=q) hs (by rintro rfl; exact hu (dvd_zero _))
  rw [←he,symbol,hz]
  have hx := outside_unit hu
  rw [inert_tangent a hp ns hx (by simpa [hz] using z.left)
        (by simpa [hz] using z.left_nz),
    inert_tangent c hp ns hx (by simpa [hz] using z.right)
        (by simpa [hz] using z.right_nz),one_mul]

lemma at_two (hp : p = 2) (hq : q % 8 = 1) : s.symbol q = 1 := by
  subst p
  have h : (q:ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : IsSquare (q:ℚ_[2]) := Units.isSquare_coe_iff.mpr
    (FourSelmer.Local.target_square hq (u:=Units.mk0 (q:ℚ_[2]) h) rfl)
  rw [symbol,H_square_right s.left_nz h hc,H_square_right s.right_nz h hc,one_mul]

#print axioms inert
#print axioms at_two
end Site
end
end FourSelmer.Place
