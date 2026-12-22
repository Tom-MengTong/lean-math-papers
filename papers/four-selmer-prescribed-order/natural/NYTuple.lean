import NYLocal
/-! The labels have precisely the fibres of the local squareclass tuple. -/
noncomputable section
namespace FourSelmer.Sieve
variable {B : ℕ} {s t : Signed}

lemma same_sign (u : 0<s.2) (v : 0<t.2) :
    IsSquare ((value s:ℝ)*value t) ↔ s.1=t.1 := by
  have a : (0:ℝ)<s.2 := by exact_mod_cast u
  have b : (0:ℝ)<t.2 := by exact_mod_cast v
  have c := mul_pos a b
  rw [Real.isSquare_iff]
  cases i : s.1 <;> cases j : t.1 <;>
    simp [value,i,j,not_le.mpr c,c.le]

lemma remove_sign (g : s.1=t.1) {p : ℕ} [Fact p.Prime] :
    (value s:ℚ_[p])*value t = (s.2:ℚ_[p])*t.2 := by
  cases i : t.1 <;> simp [value,g,i]

theorem tuple_iff (L : Level B) (u : Squarefree s.2) (v : Squarefree t.2) :
    Agree B (value s) (value t) ↔ code B s=code B t := by
  have a := Nat.coprime_div_gcd_of_squarefree (n:=B) u
  have b := Nat.coprime_div_gcd_of_squarefree (n:=B) v
  have eq (f : s.1=t.1) (g : s.2.gcd B = t.2.gcd B) (p : ℕ) [Fact p.Prime] :
      IsSquare ((value s:ℚ_[p])*value t) ↔
        IsSquare (((s.2 / (s.2.gcd B):ℕ):ℚ_[p])*((t.2 / (t.2.gcd B):ℕ):ℚ_[p])) := by
    have d : 0 < s.2.gcd B := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero u.ne_zero)
    have e : IsUnit ((s.2.gcd B:ℕ):ℚ_[p]) := (Nat.cast_ne_zero.mpr d.ne').isUnit
    rw [remove_sign f]
    conv_rhs => rw [←unit_mul e]
    apply Iff.of_eq
    congr 1
    conv_rhs =>
      rw [sq,mul_mul_mul_comm,←Nat.cast_mul,←Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
        g,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have j := same_sign (Nat.pos_of_ne_zero u.ne_zero) (Nat.pos_of_ne_zero v.ne_zero)
  rw [code,code,Prod.mk.injEq,Prod.mk.injEq,keys L a b]
  constructor
  · intro h
    have f := j.mp h.1
    have g := agree_old (by rwa [value_abs]) (by rwa [value_abs]) h
    rw [value_abs,value_abs] at g
    exact ⟨f,g,fun p _ i => (eq f g p).mp (h.2 p i)⟩
  · rintro ⟨f,g,h⟩
    exact ⟨j.mpr f,fun p _ i => (eq f g p).mpr (h p i)⟩

theorem tuple_integer (L : Level B) {x y : ℤ} (u : Squarefree x) (v : Squarefree y) :
    Agree B x y ↔ code B (encode x)=code B (encode y) := by
  have h := tuple_iff L (s:=encode x) (t:=encode y)
    (Int.squarefree_natAbs.mpr u) (Int.squarefree_natAbs.mpr v)
  rwa [decode,decode] at h

#print axioms tuple_integer
end FourSelmer.Sieve
