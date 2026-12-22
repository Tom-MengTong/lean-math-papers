import CVSign
/-! Projective points on the diagonal two-cover
b y² - a x² = U t², a x² - c z² = V t².
Only the two omitted-coordinate conics in use must be nonzero. -/
noncomputable section
namespace FourSelmer.Place.Cover
variable {K L : Type*} [Field K] [Field L] {U V a b c : K}

structure Sol (U V a b c : K) where
  x : K
  y : K
  z : K
  t : K
  left : b*y^2 - a*x^2 = U*t^2
  right : a*x^2 - c*z^2 = V*t^2
  proper : x = 0 → y = 0 → z = 0 → t = 0 → False

def Sol.map (s : Sol U V a b c) (f : K →+* L) : Sol (f U) (f V) (f a) (f b) (f c) where
  x := f s.x
  y := f s.y
  z := f s.z
  t := f s.t
  left := by simpa only [map_sub,map_mul,map_pow] using congrArg f s.left
  right := by simpa only [map_sub,map_mul,map_pow] using congrArg f s.right
  proper h1 h2 h3 h4 := s.proper ((map_eq_zero f).mp h1) ((map_eq_zero f).mp h2)
    ((map_eq_zero f).mp h3) ((map_eq_zero f).mp h4)

lemma Sol.outer (s : Sol U V a b c) : b*s.y^2 - c*s.z^2 = (U+V)*s.t^2 := by
  linear_combination s.left + s.right

def infinity {x y z : K} (U V : K) (hx : 1 = a*x^2) (hy : 1 = b*y^2) (hz : 1 = c*z^2) :
    Sol U V a b c where
  x := x
  y := y
  z := z
  t := 0
  left := by rw [←hx,←hy]; ring
  right := by rw [←hx,←hz]; ring
  proper h _ _ _ := by simp [h] at hx

def affine {x y z u : K} (hx : u = a*x^2) (hy : u+U = b*y^2) (hz : u-V = c*z^2) :
    Sol U V a b c where
  x := x
  y := y
  z := z
  t := 1
  left := by rw [←hx,←hy]; ring
  right := by rw [←hx,←hz]; ring
  proper _ _ _ h := one_ne_zero h

#print axioms Sol.map
#print axioms Sol.outer
#print axioms infinity
#print axioms affine
end FourSelmer.Place.Cover
