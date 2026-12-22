import CVAdjoin
import CVRep

/-! Under the actual descent equivalence, multiplying two triples with
square cancellations is addition of cohomology classes. -/
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {τ : QFinPlaces} {σ : QRealPlace} {W : WeierstrassCurve ℚ}
  [W.IsElliptic] [W.IsCharNeTwoNF] {U V a b c a' b' c' : ℚ} {x y z : Two W τ σ}

lemma Represents.plus (h : Represents x U V a b c) (h' : Represents y U V a' b' c') :
    Represents (x+y) U V (a*a') (b*b') (c*c') := by
  let l : (Tier.sel W τ (fun _ : Unit => σ) 2).toSubgroup := ⟨Multiplicative.ofAdd x.val,x.property⟩
  let r : (Tier.sel W τ (fun _ : Unit => σ) 2).toSubgroup := ⟨Multiplicative.ofAdd y.val,y.property⟩
  exact (congrArg (fun u : W.toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ) =>
    Family.Writes W.toAffine U V (a*a') (b*b') (c*c') u.val)
    (map_mul (explicit₂ W τ σ) l r)).mpr (Family.Writes.mul h h')

lemma Represents.compare (h : Represents x U V a b c) (h' : Represents y U V a' b' c')
    (e : Family.Separated W.toAffine U V) {i j k : ℚ} (ha : a' = a*i^2) (hb : b' = b*j^2)
    (hc : c' = c*k^2) : x = y := by
  have eq := Family.Writes.compare h h' e ha hb hc
  exact Multiplicative.ofAdd.injective <| (explicit₂ W τ σ).injective (Subtype.ext eq)

theorem Represents.combine {A B C D E F : ℕ} (e : Family.Separated W.toAffine U V)
    (h : Represents x U V ((A:ℚ)*B) B A) (h' : Represents y U V ((C:ℚ)*D) D C)
    (g : Represents z U V ((E:ℚ)*F) F E)
    (w : ∃ i : ℕ, A*C = E*i^2) (v : ∃ j : ℕ, B*D = F*j^2) :
    z = x + y := by
  obtain ⟨i,hi⟩ := w
  obtain ⟨j,hj⟩ := v
  have ei : (A:ℚ)*C = (E:ℚ)*i^2 := by exact_mod_cast hi
  have ej : (B:ℚ)*D = (F:ℚ)*j^2 := by exact_mod_cast hj
  apply g.compare (h.plus h') e (i:=(i:ℚ)*j) _ ej ei
  linear_combination ((B:ℚ)*D)*ei + ((E:ℚ)*i^2)*ej

#print axioms Represents.plus
#print axioms Represents.compare
#print axioms Represents.combine
end FourSelmer.Pick
