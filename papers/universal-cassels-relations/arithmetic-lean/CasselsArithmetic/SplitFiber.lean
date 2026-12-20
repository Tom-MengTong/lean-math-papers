module
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree

public import CasselsArithmetic.RootTransport
public import CasselsArithmetic.SecondLift

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
abbrev XH (r : Row) (D : ℕ) (K : Type) [Field K] [CharZero K] :=
  H1 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2)
abbrev XP (r : Row) (D : ℕ) (K : Type) [Field K] [CharZero K] :=
  ((Xcurve r D)⁄K).toAffine.Point
abbrev EP (r : Row) (D : ℕ) (K : Type) [Field K] [CharZero K] :=
  ((model (coeffA r D) (coeffB r D))⁄K).toAffine.Point
variable {r : Row} {D : ℕ}
  [(Xcurve r D).IsElliptic] [(model (coeffA r D) (coeffB r D)).IsElliptic]
  {K : Type} [Field K] [CharZero K] [DecidableEq K] {u : K}
  (h : Good r D) (e : u^2 = 5)

abbrev fstRead (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic]
    (K : Type) [Field K] [CharZero K] [DecidableEq K] :=
  readT (-2*coeffA r D) (coeffT r D) K

include h in
theorem fiber_zero (z : XH r D K) (a : fstRead r D K z = 0) :
    z ∈ (ordMap (Xcurve r D) K).range ↔ ∃ Q : EP r D K, project Q = readP r D e z := by
  obtain ⟨φ,d,rds⟩ := h.read_both
  obtain ⟨η,i,p⟩ := (rds K).1
  have m := (rds K).2
  change read_here (a := -2*coeffA r D) (b := coeffT r D) (V := model (coeffA r D) (coeffB r D))
    (K := K) (φ.dual.baseChange K).dual at m
  have em : φ.dual.baseChange K = (φ.baseChange K).dual := Isogeny.dual_map φ (algebraMap ℚ K)
  rw [em,Isogeny.dual_dual] at m
  obtain ⟨ξ,j,q⟩ := m
  let ψ := (φ.baseChange K).dual
  have deg : ψ.degree = 2 := (φ.baseChange K).degree_dual.trans (by
    exact (φ.degree_map (algebraMap ℚ K)).trans d)
  have kill : (ofIsogeny ψ).pointMap (localT (-2*coeffA r D) (coeffT r D) K) = 0 := by
    unfold ψ
    rw [← em]
    exact killed_over φ.dual K (φ.degree_dual.trans d) h.only_two.2
  have lift (Q : EP r D K) :
      readP r D e (ordMap (Xcurve r D) K ((ofIsogeny (φ.baseChange K)).pointMap Q)) = project Q := by
    have e' := second_lift marked_smooth (root_smooth (target_root r D u e))
      (label_y _) (h.roots_ne e).2.symm ψ deg kill η i Q
    unfold ψ at e'
    rw [Isogeny.dual_dual] at e'
    exact e'.trans (p Q)
  have exact0 (P : XP r D K) :
      project P = 0 ↔ ∃ Q : EP r D K, (ofIsogeny (φ.baseChange K)).pointMap Q = P := by
    rw [← Isogeny.kummerMap_eq_zero_iff,← q]
    exact ⟨fun eq => (explicitCoeff1_bijective _ _ j).injective (eq.trans (map_zero _).symm),
      fun t => by rw [t,map_zero]⟩
  constructor
  · rintro ⟨P,rfl⟩
    obtain ⟨Q,t⟩ := (exact0 P).mp a
    rw [← t]
    exact ⟨Q,(lift Q).symm⟩
  rintro ⟨Q,t⟩
  refine ⟨(ofIsogeny (φ.baseChange K)).pointMap Q,read_ext h e _ _ ?_ ((lift Q).trans t)⟩
  exact ((exact0 _).mpr ⟨Q,rfl⟩).trans a.symm

include h in
theorem fiber_at (z : XH r D K) (P : XP r D K) (a : fstRead r D K z = project P) :
    z ∈ (ordMap (Xcurve r D) K).range ↔
    ∃ Q : EP r D K, project Q = readP r D e z - readP r D e (ordMap (Xcurve r D) K P) := by
  have eq : fstRead r D K (z - ordMap (Xcurve r D) K P) = 0 := by
    rw [map_sub,a]; exact sub_self _
  rw [← map_sub,← fiber_zero h e _ eq]
  have t : ordMap (Xcurve r D) K P ∈ (ordMap (Xcurve r D) K).range := ⟨P,rfl⟩
  constructor
  · exact fun m => AddSubgroup.sub_mem _ m t
  · intro m; simpa using AddSubgroup.add_mem _ m t
omit [(model (coeffA r D) (coeffB r D)).IsElliptic] in
include h in
theorem real_image (z : XH r D ℝ) :
    z ∈ (ordMap (Xcurve r D) ℝ).range ↔ fstRead r D ℝ z = 0 := by
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  constructor
  · rintro ⟨P,rfl⟩
    change project P = 0
    let v := ((Xcurve r D)⁄ℝ).twoDescentUnit marked_smooth marked_y P
    have e : project P = value v := project_value P
    have pos := (at_infinity h v.ne_zero).1.mp ⟨v,rfl,P,e⟩
    rw [e,← show value (1:ℝˣ) = 0 by simp [value],value_eq_square,Units.val_one,mul_one]
    exact real_square pos.le
  intro a
  have sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  apply (fiber_zero h sq _ a).mpr
  obtain ⟨v,hv⟩ := kummerMap_surjective (two_unit ℝ) (.ofAdd (readP r D sq z))
  obtain ⟨u,e,P,b⟩ := (at_infinity h v.ne_zero).2
  rw [show u = v from Units.ext e] at b
  exact ⟨P,b.trans (congrArg Multiplicative.toAdd hv)⟩

omit [(model (coeffA r D) (coeffB r D)).IsElliptic] in
theorem real_compatible {s : Row} [(Xcurve s D).IsElliptic] (h : Good r D) (k : Good s D)
    {g : Closure} (hg : g^2 = 5) (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ) :
    Compatible h k hg ι := by
  intro z
  rw [real_image k,real_image h,fstRead,carry_first]

end
end CasselsRelations.Arith
