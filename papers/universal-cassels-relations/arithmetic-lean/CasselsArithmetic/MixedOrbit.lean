module

public import CasselsArithmetic.MixedRead
public import CasselsArithmetic.MixedAxes

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Primes CasselsRelations.Frame
variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

open Delta
theorem stable (σ : G) (e : σ g = g) :
    ∃ d, σ • oriented h hg = signed d (oriented h hg) := by
  obtain ⟨y,p,v⟩ := position h hg
  have q : σ (H r D g) = H r D g := by simp [H,e,map_ofNat]
  have r' : (σ y)^2 = y^2 := by
    have i := p.1
    rw [equation_iff] at i
    simp only [HalfData.c1,HalfData.c2,HalfData.c3,HalfData.c4,HalfData.c6,
      zero_mul,add_zero] at i
    have j := congrArg σ i
    rw [i]
    simpa only [map_pow,map_mul,map_add,q,map_ratCast] using j
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp r' with t|t
  · refine ⟨0,Subtype.ext ?_⟩
    rw [signed,ite_eq_left rfl,coe_smul_torsionCoeff,v,smul_pointCoeffEquiv,Point.map_some]
    simp [q,t]
  refine ⟨1,Subtype.ext ?_⟩
  rw [signed,ite_eq_right one_ne_zero,coe_smul_torsionCoeff,AddSubgroup.coe_neg,
    v,smul_pointCoeffEquiv,Point.map_some,← map_neg,Point.neg_some]
  simp [negY,q,t]

def rootFactor (r : Row) (g : Closure) := (r.x:Closure)+g*r.y

omit [(Xcurve r D).IsElliptic] in
theorem rootFactor_ne (h : Good r D) (hg : g^2 = 5) : rootFactor r g ≠ 0 := by
  have e : rootFactor r g * rootFactor r (-g) = (r.W:Closure) := by
    simp only [rootFactor,Row.W]
    push_cast
    linear_combination -(r.y:Closure)^2*hg
  have w : (r.W:Closure) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp h.w
  exact left_ne_zero_of_mul (e ▸ w)

theorem branch (r : Row) (D : ℕ) (hg : g^2 = 5) :
    H r D g - targetX r D g = (D:Closure)*(2*g-10)*Z r g*rootFactor r g^2 := by
  rw [target_factor _ _ g hg]
  unfold H
  rw [← norm r hg]
  have u : 4*g*Z r (-g)-(10+2*g)*Z r g = (2*g-10)*rootFactor r g^2 := by
    unfold Z rootFactor Row.A Row.B
    push_cast
    linear_combination (-2*g*(r.y:Closure)^2 + 10*(r.y:Closure)^2 -
      10*(r.x:Closure)*r.y)*hg
  rw [show (D:Closure)*(2*g-10)*Z r g*rootFactor r g^2 =
    D*Z r g*((2*g-10)*rootFactor r g^2) by ring,← u]
  unfold Z
  ring
omit [(Xcurve r D).IsElliptic] in
theorem Zne (h : Good r D) (hg : g^2 = 5) : Z r g ≠ 0 := by
  apply left_ne_zero_of_mul (b := Z r (-g))
  rw [norm r hg]
  exact_mod_cast Int.natAbs_ne_zero.mp h.n

omit [(Xcurve r D).IsElliptic] in
theorem Hne (h : Good r D) (hg : g^2 = 5) : H r D g ≠ 0 := by
  have gn : g ≠ 0 := by intro i; rw [i] at hg; norm_num at hg
  have r₁ : (r.N:Closure) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp h.n
  have d : (D:Closure) ≠ 0 := by exact_mod_cast h.d.ne'
  unfold H
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) gn) d) r₁

omit [(Xcurve r D).IsElliptic] in
theorem branch_ne (h : Good r D) (hg : g^2 = 5) : H r D g - targetX r D g ≠ 0 := by
  have q : 2*g-10 ≠ 0 := by
    intro t
    have f : g = 5 := by linear_combination t / 2
    rw [f] at hg; norm_num at hg
  rw [branch r D hg]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast h.d.ne') q)
    (Zne h hg)) (pow_ne_zero _ (rootFactor_ne h hg))

end Mixed
end
end CasselsRelations.Arith
