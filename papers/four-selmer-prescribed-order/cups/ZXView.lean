import ZXFrame
import ZXSignal
import NormElem

/-! Localize an entire ordered triple, including the labels of a
single lift. Rational tangents are transported without changing signs. -/
noncomputable section
open WeierstrassCurve TauCeti ContCohomology CasselsRelations.Arith
namespace FourSelmer.Bridge
open Delta
variable {K : Type} [Field K] [CharZero K]
    {X : WeierstrassCurve K} [X.IsElliptic]
    {T U V : X.TorsionCoeff 2} {e i j s : SeparableClosure K}
    {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
    {A : CharBit K} {b : ℕ} {a c : FourSelmer.Place.Point b}
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K

structure View (T U V : X.TorsionCoeff 2) (e i j : L) : Prop where
  first : Face T e
  second : Face U i
  third : Face V j
  roots : Roots (X⁄L) e i j

theorem View.trivial (h : View T U V e i j) (g : G) (z : X.TorsionCoeff 2) :
    g • z = z := by
  have k := Twist.span_four (X.natCard_torsionCoeff (two_unit K)) (Mixed.two_zero _)
    h.first.nz h.second.nz (h.first.ne h.second h.roots.ie.symm) z
  rcases k with rfl|rfl|rfl|rfl <;> simp only [smul_zero,smul_add,h.first.invariant,h.second.invariant]

theorem norm_point (a : FourSelmer.Place.Point b)
    (q : s^2 = b) (m : (a.N:L) = i-e) :
    NormDatum s (i-e) a.x a.y where
  first g := map_ratCast _ _
  second g := map_ratCast _ _
  norm := by rw [←m,q,FourSelmer.Place.Point.N];push_cast;rfl

structure Chosen (D : View T U V e i j)
    (a c : FourSelmer.Place.Point b) (F : Lift x) (A : CharBit K) (s : L) : Prop where
  source : Signal x T b A s
  left : (a.N:L) = i-e
  right : (c.N:L) = j-e
  α : Reads F A D.second.nz (gamma s a.x a.y (i-e))
  β : Reads F A D.third.nz (gamma s c.x c.y (j-e))

section
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {P Q R : W.TorsionCoeff 2}
    {u v w r : SeparableClosure ℚ}
    {z : Z1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff 2)} {B : CharBit ℚ} {F : Lift z}
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "C" => SeparableClosure ℚ

theorem View.choose (D : View P Q R u v w) (m : Signal z P b B r)
    (l : (a.N:C) = v-u) (n : (c.N:C) = w-u) :
    ∃ F : Lift z, Chosen D a c F B r := by
  obtain ⟨f,h,k⟩ := global_lift D.first D.second D.third D.roots.ie D.roots.je D.roots.ji.symm
    m.control (norm_point a m.sq l) (norm_point c m.sq n) m.law
  exact ⟨f,m,l,n,h,k⟩

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
theorem View.toPlace (D : View P Q R u v w)
    (E : Frame ((W⁄K)⁄L) (ι u) (ι v) (ι w)) :
    View (X:=W⁄K) (W.torsionCoeffBaseChange ι 2 P) (W.torsionCoeffBaseChange ι 2 Q) (W.torsionCoeffBaseChange ι 2 R) (ι u) (ι v) (ι w) :=
  ⟨D.first.res ι E.roots.base E.dy,D.second.res ι E.flip.roots.base E.flip.dy,
    D.third.res ι E.last.roots.base E.last.dy,E.roots⟩

set_option maxHeartbeats 1100000
theorem Chosen.toPlace {D : View P Q R u v w} (h : Chosen D a c F B r)
    (E : Frame ((W⁄K)⁄L) (ι u) (ι v) (ι w)) :
    Chosen (D.toPlace ι E) a c (Quarta.loc ι F) (restrict ι B) (ι r) := by
  refine ⟨h.source.loc ι,?_,?_,?_,?_⟩
  · rw [← map_sub,←h.left,map_ratCast]
  · rw [← map_sub,←h.right,map_ratCast]
  · have k := h.α.res ι (D.toPlace ι E).second.nz
    rw [res_gamma,map_ratCast,map_ratCast,map_sub] at k
    exact k
  have k := h.β.res ι (D.toPlace ι E).third.nz
  rw [res_gamma,map_ratCast,map_ratCast,map_sub] at k
  exact k
end
#print axioms View.choose
#print axioms Chosen.toPlace
end FourSelmer.Bridge
