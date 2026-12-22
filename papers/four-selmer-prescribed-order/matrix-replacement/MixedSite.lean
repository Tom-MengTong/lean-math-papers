import TangentLaw

/-! Both mixed tangents on the same projective intersection. We use
e.N = 2dS and R = 2dM. At infinity the target is positive. -/
namespace FourSelmer.Place
noncomputable section
variable {a p B : ℕ} {R : ℚ} {e : Point a}

structure MSite {a : ℕ} (e : Point a) (R : ℚ) (p : ℕ) [Fact p.Prime] where
  x : ℚ_[p]
  y : ℚ_[p]
  z : ℚ_[p]
  t : ℚ_[p]
  first : y^2 - a*z^2 = e.N*t^2
  second : a*(x^2-z^2) = R*t^2
  nz : e.tangent y z t ≠ 0
  sep : x-z ≠ 0

namespace MSite
variable [Fact p.Prime] (s : MSite e R p)
def symbol (B : ℕ) := H p (e.tangent s.y s.z s.t) B * H p (s.x-s.z) B

lemma trivial (hn : (B:ℚ_[p]) ≠ 0) (hs : IsSquare (B:ℚ_[p])) :
    s.symbol B = 1 := by
  rw [symbol,H_square_right s.nz hn hs,H_square_right s.sep hn hs,one_mul]

theorem scaled (ht : s.t ≠ 0) (hb : B ≠ 0) :
    ∃ w : MSite e R p, w.t = 1 ∧ w.symbol B = s.symbol B := by
  have eq : e.tangent (s.y/s.t) (s.z/s.t) 1 = e.tangent s.y s.z s.t / s.t := by
    unfold Point.tangent; field_simp
  refine ⟨⟨s.x/s.t,s.y/s.t,s.z/s.t,1,?_,?_,by rw [eq]; exact div_ne_zero s.nz ht,
    by rw [←sub_div]; exact div_ne_zero s.sep ht⟩,rfl,?_⟩
  · rw [div_pow,div_pow,one_pow,mul_one]; field_simp; linear_combination s.first
  · rw [div_pow,div_pow,one_pow,mul_one]; field_simp; linear_combination s.second
  · have hb' : (B:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hb
    simp only [symbol,eq,←sub_div,H_div _ ht hb']
    rw [mul_mul_mul_comm,H_self ht hb',mul_one]

theorem finite_of_inert (ns : ¬IsSquare (a:ZMod p)) : s.t ≠ 0 := by
  intro ht
  have hl := s.first
  rw [ht,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hl
  have h := inert_size ns s.y s.z
  rw [hl,norm_zero] at h
  have h1 := (le_max_left _ _).trans h.ge
  have h2 := (le_max_right _ _).trans h.ge
  have hy : s.y = 0 := norm_eq_zero.mp (by nlinarith)
  have hz : s.z = 0 := norm_eq_zero.mp (by nlinarith)
  exact s.nz (by simp [Point.tangent,hy,hz,ht])

end MSite

/-- The mixed instance of Cassels' tangent rule. Only the common
quadrics and nonvanishing representatives occur here. -/
structure MixedTangents {a : ℕ} (e : Point a) (R : ℚ) (B : ℕ) (value : ℂ) : Prop where
  available : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (MSite e R p)
  rule : ∀ f : ℕ → ℂ, f.HasFiniteMulSupport →
    (∀ p : ℕ, ¬p.Prime → f p = 1) →
    (∀ p : ℕ, ∀ [Fact p.Prime], ∃ s : MSite e R p, s.symbol B = f p) →
    value = ∏ᶠ p : ℕ, f p

#print axioms MSite.scaled
#print axioms MSite.finite_of_inert
end
end FourSelmer.Place
