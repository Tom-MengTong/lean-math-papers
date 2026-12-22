import ULRam

/-! At p = a the product is unchanged even when changing the
rational point on the same norm conic. -/
noncomputable section
namespace FourSelmer.Place.Constancy
variable {p B : ℕ} [f : Fact p.Prime] {d R : ℚ} {a c : Point p}

lemma scale_ram (s : MSite a R p) (hb : B ≠ 0) :
    ∃ w : MSite a R p, w.t = 1 ∧ w.symbol B = s.symbol B :=
  s.scaled (regular not_square s.first s.nz) hb

lemma field_eq {x : ℚ_[p]} (hx : x ≠ 0)
    (hb : (B:ℚ_[p]) ≠ 0) (hs : IsSquare ((p:ℚ_[p])*B)) :
    H p x B = H p x p :=
  same_square (Nat.cast_ne_zero.mpr f.out.ne_zero) hb hs hx

lemma linear_h (s : MSite a R p) (h : s.t = 1)
    (hb : (B:ℚ_[p]) ≠ 0) (hs : IsSquare ((p:ℚ_[p])*B)) :
    s.symbol B = H p (-2) p * H p (s.x-s.z) B := by
  rw [MSite.symbol,field_eq s.nz hb hs,h]
  rw [affine a (Nat.cast_ne_zero.mpr f.out.ne_zero)
    (by simpa [h] using s.first) (by simpa [h] using s.nz)]

lemma sign_R (hb : (B:ℚ_[p]) ≠ 0) (hs : IsSquare ((p:ℚ_[p])*B))
    (hr : H p R B = 1) (hm : H p (-1) B = 1) :
    H p ((R:ℚ_[p])/p) B = 1 := by
  have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr f.out.ne_zero
  have h1 := norm_H (neg_ne_zero.mpr hp) hp (u:=0) (v:=1) (by ring)
  rw [←field_eq (neg_ne_zero.mpr hp) hb hs,negate hm] at h1
  rw [H_div _ hp hb,hr,h1,mul_one]

lemma ram_data (s : MSite a R p) (h : s.t = 1) :
    s.y^2 - p*s.x^2 = (a.N:ℚ_[p])-R ∧ s.y^2 - p*s.z^2 = a.N ∧
    s.x^2-s.z^2 = (R:ℚ_[p])/p := by
  have he := s.first
  have hr := s.second
  rw [h,one_pow,mul_one] at he hr
  refine ⟨by linear_combination he - hr,he,?_⟩
  rw [eq_div_iff (Nat.cast_ne_zero.mpr f.out.ne_zero),mul_comm,hr]

theorem overlap (s : MSite a R p) (w : MSite c R p) (e : a.N = c.N)
    (hp : p ≠ 2) (hb : (B:ℚ_[p]) ≠ 0) (hs : IsSquare ((p:ℚ_[p])*B))
    (hm : H p (-1) B = 1) (hr : H p R B = 1)
    (hn : ‖(a.N:ℚ_[p])/p‖ = 1) (hg : ‖((a.N:ℚ_[p])-R)/p‖ = 1)
    (hu : ‖(R:ℚ_[p])/p‖ = 1) : s.symbol B = w.symbol B := by
  obtain ⟨i,h₁,e₁⟩ := scale_ram s (Nat.cast_ne_zero.mp hb)
  obtain ⟨j,h₂,e₂⟩ := scale_ram w (Nat.cast_ne_zero.mp hb)
  rw [←e₁,←e₂,linear_h i h₁ hb hs,linear_h j h₂ hb hs]
  obtain ⟨ix,iz,idiff⟩ := ram_data i h₁
  have hj := ram_data j h₂
  rw [←e] at hj
  obtain ⟨u,v,r₁,r₂,_,_,hx⟩ := same_units ix hj.1 hg
  obtain ⟨y,z,t₁,t₂,hz,_,hz'⟩ := same_units iz hj.2.1 hn
  have a₁ := diff_unit hz.le (idiff.symm ▸ hu)
  have a₂ := conjugate hb (x:=j.x) (z:=j.z) (by rw [hj.2.2,sign_R hb hs hr hm]) j.sep
  congr 1
  rw [←r₁,←t₁,←r₂,←t₂]
  exact orient_sign hp hb hm hx hz' (by rwa [r₁,t₁]) (by rwa [r₂,t₂])

#print axioms overlap
end FourSelmer.Place.Constancy
