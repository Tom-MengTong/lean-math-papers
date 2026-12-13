module

public import VisibilityTwins.Growth
public import VisibilityTwins.Curves
public import VisibilityTwins.Primes

@[expose] public section

/-! Integral coordinates and strict growth at two for the rational twists. -/
namespace VisibilityTwins.Growth

/-- Translation parameters for integral models of C(aD,bD²). -/
structure Model where
  a : ℤ
  b : ℤ
  d : ℤ
  u : ℤ
  B : ℤ
  C₀ : ℤ
  u_ne : u ≠ 0
  linear : 4*(3*d+a) = -3*u^2
  quad : 3*d^2+2*a*d+b = u^4*B
  const : d*(d^2+a*d+b) = u^6*C₀
  odd : (B+C₀) % 2 = 1

def left : Model :=
  ⟨25350,2471625,-8451,2,-13233492,18531699291,by decide,by decide,by decide,by decide,by decide⟩
def right : Model :=
  ⟨-50700,632736000,16896,4,-875367,254032416,by decide,by decide,by decide,by decide,by decide⟩
def auxiliary : Model :=
  ⟨-199290,9930136905,66429,2,-206793612,1146225685671,by decide,by decide,by decide,by decide,by decide⟩

variable {a b d u B C₀ D A x y : ℚ}

lemma translated (h₁ : 4*(3*d+a) = -3*u^2) (h₂ : 3*d^2+2*a*d+b = u^4*B)
    (h₃ : d*(d^2+a*d+b) = u^6*C₀) (h₄ : 4*A = 3*D+1) (X : ℚ) :
    4*(u^2*X+d*D)*((u^2*X+d*D)^2+a*D*(u^2*X+d*D)+b*D^2) =
      u^6*den A (B*D^2) (C₀*D^3) X := by
  unfold den
  linear_combination u^4*D*X^2*h₁ + 4*u^2*D^2*X*h₂ + 4*D^3*h₃ + u^6*X^2*h₄

lemma shifted_num (h₁ : 4*(3*d+a) = -3*u^2) (h₂ : 3*d^2+2*a*d+b = u^4*B)
    (h₃ : d*(d^2+a*d+b) = u^6*C₀) (h₄ : 4*A = 3*D+1) (X : ℚ) :
    ((u^2*X+d*D)^2-b*D^2)^2 - d*D*4*(u^2*X+d*D)*
      ((u^2*X+d*D)^2+a*D*(u^2*X+d*D)+b*D^2) =
    u^8*num A (B*D^2) (C₀*D^3) X := by
  let e := 3*d^2+2*a*d+b
  let g := d*(d^2+a*d+b)
  have he : e = u^4*B := h₂
  have hg : g = u^6*C₀ := h₃
  have hd : 4*(3*d+a)*D = (1-4*A)*u^2 := by
    linear_combination D*h₁+u^2*h₄
  calc
    _ = u^8*X^4-2*e*D^2*u^4*X^2-8*g*D^3*u^2*X+e^2*D^4-4*(3*d+a)*D*g*D^3 := by
      unfold e g
      ring
    _ = _ := by rw [he,hg,hd]; unfold num; ring

def coord (M : Model) (D : ℤ) (x : ℚ) := (x-M.d*(D:ℚ))/(M.u:ℚ)^2

lemma model_law (M : Model) (D A : ℤ) (hA : 4*A = 3*D+1)
    (hy : y ≠ 0) (h : (VisibilityTwins.C (M.a*(D:ℚ)) (M.b*(D:ℚ)^2)).Equation x y) :
    curve (A:ℚ) (M.B*(D:ℚ)^2) (M.C₀*(D:ℚ)^3) (coord M D x)
      (y/(M.u:ℚ)^3-coord M D x/2) ∧
    coord M D (((x^2-M.b*(D:ℚ)^2)/(2*y))^2) *
      den (A:ℚ) (M.B*(D:ℚ)^2) (M.C₀*(D:ℚ)^3) (coord M D x) =
      num (A:ℚ) (M.B*(D:ℚ)^2) (M.C₀*(D:ℚ)^3) (coord M D x) := by
  have hu : (M.u:ℚ) ≠ 0 := by exact_mod_cast M.u_ne
  have h₁ : 4*(3*(M.d:ℚ)+M.a) = -3*(M.u:ℚ)^2 := by exact_mod_cast M.linear
  have h₂ : 3*(M.d:ℚ)^2+2*(M.a:ℚ)*M.d+M.b = (M.u:ℚ)^4*M.B := by exact_mod_cast M.quad
  have h₃ : (M.d:ℚ)*((M.d:ℚ)^2+M.a*M.d+M.b) = (M.u:ℚ)^6*M.C₀ := by
    exact_mod_cast M.const
  have h₄ : 4*(A:ℚ) = 3*(D:ℚ)+1 := by exact_mod_cast hA
  have hz : (M.u:ℚ)^2*coord M D x + M.d*D = x := by unfold coord; field_simp; ring
  have ht := translated h₁ h₂ h₃ h₄ (coord M D x)
  have hn := shifted_num h₁ h₂ h₃ h₄ (coord M D x)
  have he := (equation ..).mp h
  rw [hz, mul_assoc 4, ← he] at ht
  rw [hz] at hn
  constructor
  · unfold curve
    unfold den at ht
    field_simp
    linear_combination ht
  · have e : den (A:ℚ) (M.B*(D:ℚ)^2) (M.C₀*(D:ℚ)^3) (coord M D x) =
        4*y^2/(M.u:ℚ)^6 := by
      apply (eq_div_iff (pow_ne_zero 6 hu)).mpr
      rw [mul_comm]; exact ht.symm
    rw [e,← mul_left_cancel_iff_of_pos (sq_pos_of_ne_zero (pow_ne_zero 4 hu))]
    rw [← pow_mul, show (4:ℕ)*2 = 8 from rfl,← hn]
    unfold coord
    conv_rhs => rw [mul_assoc (_*4), ← he]
    field_simp
    ring

open PadicInt

noncomputable def size (M : Model) (i : Input) (x : ℚ) := ‖(coord M i.D x : ℚ_[2])‖

theorem grows_on_model (M : Model) (i : Input) (hy : y ≠ 0)
    (h : (VisibilityTwins.C (M.a*(i.D:ℚ)) (M.b*(i.D:ℚ)^2)).Equation x y) :
    size M i x < size M i (((x^2-M.b*(i.D:ℚ)^2)/(2*y))^2) := by
  let A := 1+6*((i.D-1)/8)
  let B := M.B*i.D^2
  let C₀ := M.C₀*i.D^3
  have hA : 4*A = 3*i.D+1 := by
    have := i.D_residues.1
    unfold A
    omega
  have ha : toZMod (A:ℤ_[2]) = 1 := by
    rw [map_intCast,← ZMod.intCast_mod]
    change ((A % 2:ℤ):ZMod 2) = 1
    rw [show A%2 = 1 by unfold A; omega]
    decide
  have hbc : toZMod (B:ℤ_[2])+toZMod (C₀:ℤ_[2]) = 1 := by
    have ho : ((M.B+M.C₀:ℤ):ZMod 2) = 1 := by
      rw [← ZMod.intCast_mod]
      change (((M.B+M.C₀)%2:ℤ):ZMod 2) = 1
      rw [M.odd]; decide
    have ho': (i.D:ZMod 2) = 1 := by
      rw [← ZMod.intCast_mod]
      change ((i.D%2:ℤ):ZMod 2) = 1
      rw [show i.D%2 = 1 by have := i.D_residues.1; omega]; decide
    simpa [B,C₀,ho'] using ho
  obtain ⟨hc,hd⟩ := model_law M _ _ hA hy h
  unfold size
  apply grows (Y:=((y/(M.u:ℚ)^3-coord M i.D x/2:ℚ):ℚ_[2])) ha hbc
  · unfold curve B C₀
    unfold curve at hc
    have hh := congrArg (fun q : ℚ => (q:ℚ_[2])) hc
    push_cast at hh ⊢
    exact hh
  · unfold den num B C₀
    unfold den num at hd
    push_cast
    exact_mod_cast hd

end VisibilityTwins.Growth
