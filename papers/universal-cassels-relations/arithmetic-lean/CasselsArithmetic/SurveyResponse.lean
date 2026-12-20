module

public import CasselsArithmetic.EveryPlaceAdd
public import CasselsArithmetic.SurveyMass
public import CasselsArithmetic.SurveyRadical

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Survey
open Primes CasselsRelations.Frame Delta
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
  {r : Row} {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
  {g : Closure} [(Xcurve r D).IsElliptic] [∀ i, (Xcurve (b i) D).IsElliptic]
  (u : Setup r b D o q l) (h : Good r D) (hg : g^2 = 5)
  (w : ∀ i, Good (b i) D) (τ : Places)
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "Z" => Z1 (AbsoluteGaloisGroup ℚ) U
local notation "into" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

/-- Even-support response. This definition uses ordinary local Kummer
lifts and the sum of local invariants. It contains no proposed formula. -/
def response (u : Setup r b D o q l) (h : Good r D) (hg : g^2 = 5)
    (w : ∀ i, Good (b i) D) (τ : Places)
    (x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2) : F :=
  ∑ i, EveryPlace.change h (w i) hg u.adm u.ref (u.cert i) u.cv (u.cov i) τ x y

local notation "d" => response u h hg w τ

omit [Fintype J]
theorem table (x y : S) : ∃ t : Table h hg w τ x y,
    (∑ i, Delta.total (t.c i)) = into (d x y) := by
  obtain ⟨ξ,e⟩ := QuotientAddGroup.mk'_surjective _ x.val
  obtain ⟨ζ,f⟩ := QuotientAddGroup.mk'_surjective _ y.val
  choose c j s using fun i =>
    EveryPlace.computes h (w i) hg u.adm u.ref (u.cert i) u.cv (u.cov i) τ x y
  refine ⟨⟨ξ,ζ,e,f,c,j⟩,?_⟩
  rw [response,map_sum]
  exact Finset.sum_congr rfl fun i _ => s i

theorem plus_left (x y z : S) : d (x+y) z = d x z + d y z := by
  simp only [response,EveryPlace.add_left,Finset.sum_add_distrib]

theorem plus_right (x y z : S) : d x (y+z) = d x y + d x z := by
  simp only [response,EveryPlace.add_right,Finset.sum_add_distrib]

/-- Whenever the evaluations are made with common global data their
absolute sum is the response. -/
theorem sum_absolute {x y : S} {a : Data τ x y} {c : MS.LocalBr} {e : I → MS.LocalBr}
    (z : Summands h h hg τ a c) (fs : Function.HasFiniteSupport (MS.finiteInv c))
    (kill : (2:ℕ) • Delta.total c = 0)
    (p : ∀ i, Summands h (w i) hg τ a (e i))
    (s : ∀ i, Function.HasFiniteSupport (MS.finiteInv (e i))) :
    (∑ i, Delta.total (e i)) = into (d x y) := by
  have j := fun i => joint_sum h h (w i) hg τ (together h h (w i) hg τ z (p i)) fs (s i)
  rw [even_sum u.ev (fun i => Delta.total (e i)) kill
    (fun i => relative_two h h (w i) hg τ (j i)),response,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  obtain ⟨t,v,m⟩ := EveryPlace.computes h (w i) hg u.adm u.ref (u.cert i) u.cv (u.cov i) τ x y
  obtain ⟨t',v',m'⟩ := j i
  rw [← m,← m',(EveryPlace.profile h (w i) hg u.adm u.ref (u.cert i) u.cv (u.cov i) τ x y).unique v v']

end Survey
end
end CasselsRelations.Arith
