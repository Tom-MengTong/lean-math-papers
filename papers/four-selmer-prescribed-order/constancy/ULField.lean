import ULPair

/-! In a nonsplit algebra the tangent itself, divided by -2, is a
norm up to the common projective scale. This treats ramification
without choosing signs of local roots. -/
noncomputable section
namespace FourSelmer.Place.Constancy
variable {p A B : ℕ} [Fact p.Prime] {x u v t : ℚ_[p]} {a c : Point A}

lemma norm_H (hx : x ≠ 0) (ha : (A:ℚ_[p]) ≠ 0)
    (e : x = u^2 - A*v^2) : H p x A = 1 :=
  Recip.norm_trivial hx ha u v e

lemma has_H {d : ℚ} (hd : Has B d) (hb : (B:ℚ_[p]) ≠ 0) :
    H p d B = 1 := by
  obtain ⟨w,rfl⟩ := hd
  refine norm_H (by exact_mod_cast w.N_ne) hb (u:=w.x) (v:=w.y) ?_
  unfold Point.N; push_cast; rfl

lemma regular (ha : ¬ IsSquare (A:ℚ_[p])) (e : u^2 - A*v^2 = a.N*t^2)
    (nz : a.tangent u v t ≠ 0) : t ≠ 0 := by
  intro ht
  rw [ht,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_eq_zero] at e
  by_cases h : v = 0
  · have hu := eq_zero_of_pow_eq_zero (show u^2 = 0 by rw [e,h]; simp)
    exact nz (by simp [Point.tangent,hu,h,ht])
  exact ha ⟨u/v,by rw [←sq,div_pow,e]; field_simp⟩

lemma same_square (ha : (A:ℚ_[p]) ≠ 0) (hb : (B:ℚ_[p]) ≠ 0)
    (hs : IsSquare ((A:ℚ_[p])*B)) (hx : x ≠ 0) : H p x B = H p x A := by
  have ht := H_square_right hx (mul_ne_zero ha hb) hs
  rw [H_mul_right,mul_comm] at ht
  rw [H_comm x B,H_comm x A]
  apply equal_of_product hx ha
  rwa [H_comm (B:ℚ_[p]),H_comm (A:ℚ_[p])]

lemma affine (a : Point A) (ha : (A:ℚ_[p]) ≠ 0)
    (e : u^2 - A*v^2 = a.N) (nz : a.tangent u v 1 ≠ 0) :
    H p (a.tangent u v 1) A = H p (-2) A := by
  have hd : (a.N:ℚ_[p]) ≠ 0 := by exact_mod_cast a.N_ne
  have hn : (-2:ℚ_[p]) ≠ 0 := by norm_num
  have h := norm_H (mul_ne_zero (mul_ne_zero hn hd) nz) ha (a.tangent_identity e).symm
  have hD := has_H (p:=p) (show Has A a.N from ⟨a,rfl⟩) ha
  rw [H_mul,H_mul,hD,mul_one,mul_comm] at h
  exact equal_of_product ha hn h

theorem internal_other (s : Site a c p)
    (ha : (A:ℚ_[p]) ≠ 0) (hb : (B:ℚ_[p]) ≠ 0)
    (hs : IsSquare ((A:ℚ_[p])*B)) : s.symbol B = 1 := by
  by_cases h : IsSquare (A:ℚ_[p])
  · rw [Site.symbol,same_square ha hb hs s.left_nz,same_square ha hb hs s.right_nz,
      H_square_right s.left_nz ha h,H_square_right s.right_nz ha h,one_mul]
  obtain ⟨w,ht,he⟩ := s.scaled (regular h s.left s.left_nz) (Nat.cast_ne_zero.mp hb)
  rw [←he,Site.symbol,same_square ha hb hs w.left_nz,same_square ha hb hs w.right_nz,
    ht,affine a ha (by simpa [ht] using w.left) (by simpa [ht] using w.left_nz),
    affine c ha (by simpa [ht] using w.right) (by simpa [ht] using w.right_nz),
    H_self (by norm_num) ha]

#print axioms internal_other
end FourSelmer.Place.Constancy
