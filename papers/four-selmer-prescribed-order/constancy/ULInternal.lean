import ULTan

/-! Local choice independence on both internal blocks at every split
prime. No averaging on local points is used. -/
noncomputable section
open FourSelmer.NormGrid
namespace FourSelmer.Place.Constancy
variable {p A B : ℕ} [Fact p.Prime] {u v t r b : ℚ_[p]} {a c : Point A}

lemma central (hr : r^2 = A) (eq : u^2 - A*v^2 = a.N*t^2)
    (nz : a.tangent u v t ≠ 0) (hb : b ≠ 0) (nd : H p a.N b = 1) :
    ∃ s, Leader (2*u) (a.N:ℚ_[p]) t b s ∧
      H p (a.tangent u v t) b = H p (2*a.val r) b * s :=
  extract (not_both hr eq nz) (by ring) (split_prod hr eq)
    (fun e => tangent_other hr eq nz e hb nd) (fun e => tangent_code hr eq nz e hb)

theorem internal_split (s : Site a c p) (hs : SplitAt A p)
    (hb : (B:ℚ_[p]) ≠ 0) (nd : H p a.N B = 1) (ne : H p c.N B = 1)
    (lev : Level (a.N:ℚ_[p]) (c.N:ℚ_[p]) B) (j : Choices) :
    s.symbol B = a.symbol j B p * c.symbol j B p := by
  have hr := root_field j hs
  rw [Site.symbol,Point.symbol,Point.symbol,dite_eq_left hs,dite_eq_left hs]
  rw [cancel hs.2.1 hb lev
    (central hr s.left s.left_nz hb nd) (central hr s.right s.right_nz hb ne),
    H_mul,H_mul,mul_mul_mul_comm,H_self (by norm_num) hb,one_mul]

lemma twisted (hr : r^2 = A) (eq : u^2 - A*v^2 = a.N*t^2)
    (nz : a.tangent u v t ≠ 0) (hb : b ≠ 0) (nd : H p a.N b = 1) (sm : H p (-1) b = 1) :
    ∃ s, Leader (2*(r*v)) (-(a.N:ℚ_[p])) t b s ∧
      H p (a.tangent u v t) b = H p (2*a.val r) b * s := by
  refine extract (x:=u+r*v) (y:=-(u-r*v)) ?_ (by ring) ?_ ?_ ?_
  · simpa only [ne_eq,neg_eq_zero] using not_both hr eq nz
  · rw [mul_neg,split_prod hr eq,neg_mul]
  · exact fun e => tangent_other hr eq nz e hb nd
  intro e
  rw [negate sm]
  exact tangent_code hr eq nz (neg_ne_zero.mp e) hb

#print axioms internal_split
#print axioms twisted
end FourSelmer.Place.Constancy
