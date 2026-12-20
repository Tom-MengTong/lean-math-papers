module

public import CasselsArithmetic.ScaleAll

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

theorem match_inverse (x : (E r D).TorsionCoeff 2) :
    matchTwo k h hg (matchTwo h k hg x) = x := by
  rcases Twist.span_four ((E r D).natCard_torsionCoeff (two_unit ℚ)) (twice _)
    (nonzero h hg) (nonzero h (opposite_label hg)) (separate h hg) x with e|e|e|e <;>
    simp only [e,map_zero,map_add,label_match]

omit [DecidableEq K] in
theorem carry_inverse (z : Plane.Coh ((E r D)⁄K) 2) :
    carry k h hg τ (carry h k hg τ z) = z := by
  have e : (atMap (K := K) τ (matchTwo k h hg)).comp (atMap τ (matchTwo h k hg)) =
      DistribMulActionHom.id (AbsoluteGaloisGroup K) := by
    ext1 x
    obtain ⟨y,rfl⟩ := (atTwo τ (E r D)).surjective x
    change atMap τ _ (atMap τ _ ((E r D).torsionCoeffBaseChange τ 2 y)) = _
    rw [atMap_base,atMap_base,match_inverse]
    rfl
  unfold carry
  rw [← AddMonoidHom.comp_apply,← explicitCoeff1_comp]
  simp only [e,explicitCoeff1_id,AddMonoidHom.id_apply]

omit [(E r B).IsElliptic] [DecidableEq K] in
open HalfData in
theorem unscale {m : ℕ} (e : B = D*m) (pos : 0 < m) {t : K}
    (s : (m:K) = t*t) {x y : K}
    (H : ((E r B)⁄K).toAffine.Nonsingular (m*x) (t^3*y)) :
    ((E r D)⁄K).toAffine.Nonsingular x y := by
  have nz : t ≠ 0 := fun a => (show (m:K) ≠ 0 by exact_mod_cast pos.ne')
    (by rw [s,a,zero_mul])
  have l := H.1
  apply equation_iff_nonsingular.mp
  rw [equation_iff,c1,c2,c3,c4,c6] at l ⊢
  rw [(ab r e).1,(ab r e).2,s] at l
  apply mul_left_cancel₀ (pow_ne_zero 6 nz)
  linear_combination l

theorem square_iff {m : ℕ} (e : B = D*m) (pos : 0 < m) (sq : IsSquare (m:K))
    (z : Plane.Coh ((E r D)⁄K) 2) :
    carry h k hg τ z ∈ (ordMap (E r B) K).range ↔ z ∈ (ordMap (E r D) K).range := by
  refine ⟨?_,at_square h k hg τ e pos sq z⟩
  obtain ⟨t,s⟩ := sq
  have nm : (m:K) ≠ 0 := by exact_mod_cast pos.ne'
  have nt : t ≠ 0 := fun a => nm (by rw [s,a,zero_mul])
  rintro ⟨P,u⟩
  have inj := (carry_bijective h k hg τ).injective
  cases P with
  | zero =>
    rw [← Point.zero_def,map_zero] at u
    rw [inj (u.symm.trans (map_zero _).symm)]
    exact AddSubgroup.zero_mem _
  | some x y H =>
    have div (a b : K) (ha : a ≠ 0) : ∃ c, b = a*c := ⟨a⁻¹*b,by rw [← mul_assoc,mul_inv_cancel₀ ha,one_mul]⟩
    obtain ⟨x,rfl⟩ := div _ x nm
    obtain ⟨y,rfl⟩ := div _ y (pow_ne_zero 3 nt)
    exact ⟨_,inj ((scaled_kummer h k hg τ e pos s (unscale e pos s H)).trans u)⟩

end Signed
end
end CasselsRelations.Arith
