module

public import CasselsArithmetic.SplitFiber

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖
variable {r s : Row} {D : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
   (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
   {u : ℚ_[p]} (e : u^2 = 5) (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])

omit [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic] in
theorem neg_label {x : ℚ_[p]} (a : x^2 = 5) : (-x)^2 = 5 := (neg_sq x).trans a

omit [(Xcurve s D).IsElliptic] in
include h in
theorem root_read :
    ∃ v : Rˣ, (v:R) = 4*u*(D:R) ∧
    readP r D (neg_label e)
      (ordMap (Xcurve r D) R (pointAt (target_root r D u e))) = value v := by
  have diff : targetX r D u - targetX r D (-u) = 4*u*(D:R)*(r.W:R)^2 := by
    unfold targetX;ring
  have ne : targetX r D u ≠ targetX r D (-u) := by
    have d : (D:R) ≠ 0 := by exact_mod_cast h.d.ne'
    have w : (r.W:R) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp h.w
    have gu : u ≠ 0 := by intro t;rw [t] at e;norm_num at e
    exact sub_ne_zero.mp (by rw [diff];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) gu) d) (pow_ne_zero _ w))
  unfold readP tests ordMap
  rw [explicitCoeff1_twoTorsionCharacter_kummerMap]
  apply value_factor (k := (r.W:R))
  unfold pointAt
  rw [coe_twoDescentUnit_some_of_ne _ _ _ _ ne,diff]

def givenValue (z : R) (c : ScalarH R) : Prop := ∃ v : Rˣ, (v:R) = z ∧ c = value v

omit [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic] in
theorem given_unique {x : R} {c d : ScalarH R}
    (a : givenValue x c) (b : givenValue x d) : c = d := by
  obtain ⟨v,l,rfl⟩ := a
  obtain ⟨w,m,rfl⟩ := b
  rw [show v = w from Units.ext (l.trans m.symm)]

def splitPlane (D : ℕ) (u : R) (a b : ScalarH R) : Prop :=
  let source := fun c => c = 0 ∨ givenValue (-(D:R)*(10+2*u)) c
  (a = 0 ∧ source b) ∨
    (givenValue ((D:R)*(10+2*u)) a ∧ ∃ d, givenValue (4*u*(D:R)) d ∧ source (b-d))

omit [(Xcurve s D).IsElliptic] in
include h in
theorem divisor_plane (hp : 5 < p) (sf : Squarefree D) (dv : p ∣ D) (aw : Away r p)
    (z : XH r D R) :
    z ∈ (ordMap (Xcurve r D) R).range ↔
      splitPlane D u (fstRead r D R z) (readP r D (neg_label e) z) := by
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  obtain ⟨a,b,c,d⟩ := norm_coefficients hp sf dv aw
  obtain ⟨m,n⟩ := square_coefficients r D e
  have odd : 2 < p := by omega
  have x := image_line odd (source_root r D u e) a c m
  have y := image_line odd (target_root r D u e) b d n
  have j := h.split_projection e
  let P : XP r D R := pointAt (target_root r D u e)
  have read : givenValue (4*u*(D:R)) (readP r D (neg_label e) (ordMap (Xcurve r D) R P)) :=
    root_read h e
  have src (t : ScalarH R) :
      (∃ Q : EP r D R, project Q = t) ↔ t = 0 ∨ givenValue (-(D:R)*(10+2*u)) t := by
    rw [x.2.2]
    exact or_congr_right ⟨fun l => l.symm ▸ j.1,fun l => given_unique l j.1⟩
  constructor
  · intro t
    have proj : (∃ Q : XP r D R, project Q = fstRead r D R z) := by
      obtain ⟨Q,rfl⟩ := t;exact ⟨Q,rfl⟩
    rcases (y.2.2 _).mp proj with l|l
    · exact Or.inl ⟨l,(src _).mp ((fiber_zero h (neg_label e) z l).mp t)⟩
    exact Or.inr ⟨l.symm ▸ j.2,_,read,(src _).mp ((fiber_at h (neg_label e) z P l).mp t)⟩
  · rintro (⟨l,m⟩|⟨l,t,a,b⟩)
    · exact (fiber_zero h (neg_label e) z l).mpr ((src _).mpr m)
    have w := given_unique a read
    rw [w] at b
    exact (fiber_at h (neg_label e) z P (given_unique l j.2)).mpr ((src _).mpr b)

theorem divisor_compatible (hp : 5 < p) (sf : Squarefree D) (dv : p ∣ D)
    (a : Away r p) (b : Away s p) (split : IsSquare (5:R)) :
    Compatible h k hg τ := by
  obtain ⟨v,t⟩ := split
  have q : v^2 = 5 := (sq v).trans t.symm
  intro z
  rw [divisor_plane k q hp sf dv b,divisor_plane h q hp sf dv a,carry_second,fstRead,carry_first]
end
end CasselsRelations.Arith
