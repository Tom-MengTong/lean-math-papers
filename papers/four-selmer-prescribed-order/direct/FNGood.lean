import FNVal
import CVCover

/-! The valuation of a Kummer coordinate can be odd only at a
prime occurring in one of the two corresponding root distances. -/
namespace FourSelmer.Local
open FourSelmer.Place.Cover
variable {p : ℕ} [Fact p.Prime] {x y z a b c t U V : ℚ_[p]}

lemma coordinate (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : U ≠ 0) (hv : V ≠ 0) (hu' : U.valuation = 0) (hv' : V.valuation = 0)
    (e : b*y^2 = a*x^2+U*t^2) (f : c*z^2 = a*x^2+V*t^2)
    (proper : x = 0 → y = 0 → z = 0 → t = 0 → False)
    (even : (a.valuation + b.valuation + c.valuation) % 2 = 0) :
    a.valuation % 2 = 0 := by
  by_contra h
  have r := same_parity ha hb hc hu hv hu' hv' e f proper (by omega)
  omega

lemma good (s : Sol U V a b c) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : U ≠ 0) (hv : V ≠ 0) (hs : U+V ≠ 0)
    (even : (a.valuation + b.valuation + c.valuation) % 2 = 0) :
    (U.valuation = 0 → V.valuation = 0 → a.valuation % 2 = 0) ∧
    (U.valuation = 0 → (U+V).valuation = 0 → b.valuation % 2 = 0) ∧
    (V.valuation = 0 → (U+V).valuation = 0 → c.valuation % 2 = 0) := by
  refine ⟨fun H K => ?_,fun H K => ?_,fun H K => ?_⟩
  · refine coordinate (x:=s.x) (y:=s.y) (z:=s.z) (t:=s.t) ha hb hc hu
      (neg_ne_zero.mpr hv) H ((neg_val _).trans K) ?_ ?_ s.proper even
    · linear_combination s.left
    · linear_combination -s.right
  · refine coordinate (x:=s.y) (y:=s.x) (z:=s.z) (t:=s.t) hb ha hc
      (neg_ne_zero.mpr hu) (neg_ne_zero.mpr hs) ((neg_val _).trans H) ((neg_val _).trans K)
      ?_ ?_ (fun h k => s.proper k h) (by omega)
    · linear_combination -s.left
    · linear_combination -s.outer
  · refine coordinate (x:=s.z) (y:=s.x) (z:=s.y) (t:=s.t) hc ha hb hv hs H K
      ?_ ?_ (fun h k i => s.proper k i h) (by omega)
    · linear_combination s.right
    · linear_combination s.outer

#print axioms good
end FourSelmer.Local
