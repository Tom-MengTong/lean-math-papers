import ULPair

/-! Square identity on a norm conic. A nonzero branch of a local
point suffices, with no division by its projective parameter. -/
noncomputable section
namespace FourSelmer.Place.Constancy
variable {p A : ℕ} [Fact p.Prime] {u v t r b : ℚ_[p]} {a : Point A}

lemma split_prod (hr : r^2 = A) (eq : u^2 - A*v^2 = a.N*t^2) :
    (u+r*v)*(u-r*v) = a.N*t^2 := by
  rw [←eq,←hr]
  ring

lemma identity (hr : r^2 = A) (eq : u^2 - A*v^2 = a.N*t^2) :
    a.tangent u v t * (2*a.val r*(u-r*v)) = (a.val r*(u-r*v)-a.N*t)^2 := by
  have h₁ : a.val r*(u-r*v) + a.val (-r)*(u+r*v) =
      2*a.tangent u v t + 2*a.N*t := by
    unfold Point.val Point.tangent
    rw [←hr]
    ring
  have h₂ : a.val (-r)*(u+r*v) * (a.val r*(u-r*v)) = (a.N*t)^2 := by
    rw [mul_mul_mul_comm,mul_comm (a.val (-r)),a.val_norm hr,split_prod hr eq]
    ring
  linear_combination -(a.val r*(u-r*v))*h₁ + h₂

lemma tangent_code (hr : r^2 = A) (eq : u^2 - A*v^2 = a.N*t^2)
    (nz : a.tangent u v t ≠ 0) (hx : u-r*v ≠ 0) (hb : b ≠ 0) :
    H p (a.tangent u v t) b = H p (2*a.val r) b * H p (u-r*v) b := by
  have hy := mul_ne_zero (mul_ne_zero (show (2:ℚ_[p]) ≠ 0 by norm_num) (a.val_ne hr)) hx
  rw [←H_mul]
  refine equal_of_product hb hy ?_
  rw [←H_mul]
  exact H_square_left (mul_ne_zero nz hy) hb ⟨_,(identity hr eq).trans (sq _)⟩

lemma tangent_other (hr : r^2 = A) (eq : u^2 - A*v^2 = a.N*t^2)
    (nz : a.tangent u v t ≠ 0) (hx : u+r*v ≠ 0) (hb : b ≠ 0) (nd : H p a.N b = 1) :
    H p (a.tangent u v t) b = H p (2*a.val r) b * H p (u+r*v) b := by
  have h : H p (a.val (-r)) b = H p (a.val r) b := by
    apply equal_of_product hb (a.val_ne hr)
    rw [mul_comm,←H_mul,a.val_norm hr,nd]
  rw [tangent_code (r:=-r) (by rw [neg_sq,hr]) eq nz (by simpa using hx) hb,
      H_mul,h,←H_mul,neg_mul,sub_neg_eq_add]

lemma not_both (hr : r^2 = A) (eq : u^2 - A*v^2 = a.N*t^2)
    (nz : a.tangent u v t ≠ 0) : u+r*v ≠ 0 ∨ u-r*v ≠ 0 := by
  by_contra! h
  have e := split_prod hr eq
  rw [h.1,zero_mul] at e
  have ht := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_left
    (show (a.N:ℚ_[p]) ≠ 0 by exact_mod_cast a.N_ne))
  apply nz
  have hu : u = 0 := by linear_combination h.1 / 2 + h.2 / 2
  have hv : r*v = 0 := by linear_combination h.1 / 2 - h.2 / 2
  unfold Point.tangent
  rw [hu,ht,←hr,show r^2*(a.y:ℚ_[p])*v = r*(a.y:ℚ_[p])*(r*v) by ring,hv]
  ring

#print axioms tangent_code
#print axioms tangent_other
end FourSelmer.Place.Constancy
