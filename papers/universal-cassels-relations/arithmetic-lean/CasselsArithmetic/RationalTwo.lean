module

public import CasselsArithmetic.Descent
public import CasselsArithmetic.CommonKummer
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Cardinality

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

open TauCeti Isogeny.Hom ContCohomology

def OnlyTwo {W : WeierstrassCurve ℚ} (T : W.toAffine.Point) : Prop :=
  T ≠ 0 ∧ T+T = 0 ∧ ∀ P : W.toAffine.Point, P+P = 0 → P = 0 ∨ P = T

def torsionT (a b : ℚ) [(model a b).IsElliptic] : (model a b).toAffine.Point :=
  .some 0 0 (by apply equation_iff_nonsingular.mp;rw [equation_iff];simp [model])

theorem only_two {a b k : ℚ} [(model a b).IsElliptic] (n : k ≠ 0)
    (d : a^2 - 4*b = 5*k^2) : OnlyTwo (W := model a b) (torsionT a b) := by
  refine ⟨Point.some_ne_zero _,Point.add_self_of_Y_eq (by simp [negY,model]),?_⟩
  rintro (_ | ⟨x,y,H⟩) e
  · exact Or.inl rfl
  have y0 : y = 0 := by
    by_contra t
    have ne : y ≠ (model a b).toAffine.negY x y := by simp [negY,model];intro eq;apply t;linarith
    rw [Point.add_self_of_Y_ne ne] at e
    exact Point.some_ne_zero _ e
  subst y
  right
  suffices x = 0 by subst x;rfl
  have eq := H.1
  rw [equation_iff] at eq
  change 0^2 + 0*x*0 + 0*0 = x^3+a*x^2+b*x+0 at eq
  by_contra t
  have fx := (mul_eq_zero.mp (show x*(x^2+a*x+b) = 0 by linear_combination -eq)).resolve_left t
  have q : IsSquare (5:ℚ) := by
    apply (cancel_square _ n).mp
    exact ⟨2*x+a,by linear_combination -d - 4*fx⟩
  have v : (Units.mk0 (5:ℚ) (by norm_num) : ℚ) = 5 := rfl
  apply value_five_ne v
  rw [show (0:ScalarH ℚ) = value 1 by simp [value],value_eq_square,Units.val_one,mul_one,v]
  exact q

theorem Good.only_two {r : Row} {D : ℕ} (h : Good r D) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
    OnlyTwo (W := source r D) (torsionT (coeffA r D) (coeffB r D)) ∧
    OnlyTwo (W := target r D) (rationalT r D) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  have dn := h.d
  have nn := h.n
  have w : (r.W:ℚ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp h.w
  exact ⟨Arith.only_two (a := coeffA r D) (b := coeffB r D) (k := 4*r.N.natAbs*(D:ℚ))
    (by positivity) (by rw [norm_relation,coeffT];ring),
    Arith.only_two (a := -2*coeffA r D) (b := coeffT r D) (k := 4*(r.W:ℚ)^2*D)
      (by positivity) (by rw [← norm_relation,coeffB];ring)⟩

variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
variable (φ : Isogeny W.toAffine V.toAffine) (deg : φ.degree = 2)
include deg

theorem rational_kernel : ∃ P : W.toAffine.Point, P ≠ 0 ∧ (ofIsogeny φ).pointMap P = 0 := by
  obtain ⟨z,nz,uniq⟩ := (Nat.card_eq_two_iff' (0:(ofIsogeny φ).KerCoeff)).mp
    (φ.natCard_kerCoeff_eq_degree.trans deg)
  have fixed : z ∈ H0 (AbsoluteGaloisGroup ℚ) (ofIsogeny φ).KerCoeff :=
    (FixedPoints.mem_addSubgroup _ _ _).mpr (fun σ => uniq _ (fun e => nz (by simpa using congrArg (fun x => σ⁻¹ • x) e)))
  obtain ⟨P,e⟩ := (ofIsogeny φ).kerPointMapEquivInvariants.surjective ⟨z,fixed⟩
  refine ⟨P,?_,(mem_ker_pointMapHom_iff _ _).mp P.property⟩
  intro p
  have u : P = 0 := Subtype.ext p
  rw [u,map_zero] at e
  exact nz (congrArg Subtype.val e.symm)

theorem kills_mark {T : W.toAffine.Point} (t : OnlyTwo (W := W) T) :
    (ofIsogeny φ).pointMap T = 0 := by
  obtain ⟨P,n,e⟩ := rational_kernel φ deg
  have p := φ.pointMap_dual_pointMap P
  rw [e,(ofIsogeny φ.dual).pointMap_zero,deg,two_smul] at p
  rwa [← (t.2.2 P p.symm).resolve_left n]

theorem nonzero_isogeny_class {T : W.toAffine.Point} {U : V.toAffine.Point}
    (t : OnlyTwo (W := W) T) (u : OnlyTwo (W := V) U) : φ.kummerMap U ≠ 0 := by
  intro z
  obtain ⟨P,p⟩ := Isogeny.kummerMap_eq_zero_iff.mp z
  have q := φ.pointMap_dual_pointMap P
  rw [p,deg,two_smul,kills_mark φ.dual (φ.degree_dual.trans deg) u] at q
  apply u.1
  rw [← p]
  rcases t.2.2 P q.symm with rfl|rfl
  · exact (ofIsogeny φ).pointMap_zero
  · exact kills_mark φ deg t

end
end CasselsRelations.Arith
