module

public import CasselsArithmetic.SurveyPrimes
public import CasselsArithmetic.TwistInert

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
  {h : Good r D} {w : ∀ i, Good (b i) D} {hg : g^2 = 5} {τ : Places}
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "Z" => Z1 (AbsoluteGaloisGroup ℚ) U
local notation "into" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable (u : Setup r b D o q l)
    {x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2}
    (t : Table h hg w τ x y)
local notation "xs" => fun v => Delta.localRep (τ v) t.ξ
local notation "ys" => fun v => Delta.localRep (τ v) t.ζ
local notation "cs" => fun v i => t.c i v
local notation "ref₈" => eight h h hg
local notation "rows₈" => fun i => eight h (w i) hg

open GlobalTag
variable {a a' : J → F} {m : ℤ} (j : (∏ i, (b i).N) = m^2)
    (jf : Trace.InField b 1) (z : Trace.H o b = 0)
local notation "Kx" => Secondary x.val (Primes.scalar q (dot (eps ∘ q) a) 0 a)
local notation "Ky" => Secondary y.val (Primes.scalar q (dot (eps ∘ q) a') 0 a')
local notation "Hx" => Primary x.val (Primes.scalar q 0 0 a)
local notation "Hy" => Primary y.val (Primes.scalar q 0 0 a')
include u

theorem Table.kernel_real (i : Kx) (s : dot (eps ∘ q) a = 0) :
    ∑ c, t.c c .real = 0 :=
  SmallPlace.zero_left h hg w (τ .real) (t.known u .real)
    (Eq.trans (t.rep_left .real) (i.real u.sp s _))

theorem Table.kernel_two (i : Kx) : ∑ c, t.c c (finitePlace 2) = 0 :=
  SmallPlace.zero_left h hg w (τ (finitePlace 2)) (t.known u _)
    (Eq.trans (t.rep_left _) (i.two h u.ref u.class40 _ (local_mem τ x (finitePlace 2))))

theorem Table.kernel_five (i : Kx) : ∑ c, t.c c (finitePlace 5) = 0 :=
  SmallPlace.zero_left h hg w (τ (finitePlace 5)) (t.known u _)
    (Eq.trans (t.rep_left _) (i.five h u.ref u.class40 _ (local_mem τ x (finitePlace 5))))

variable {p : ℕ} [pp : Fact p.Prime] (odd : 2 < p) (ns : ¬ IsSquare (5:ZMod p))

include odd ns in
theorem Table.kernel_inert (i : Kx) : ∑ c, t.c c (finitePlace p) = 0 := by
  have n : ¬IsSquare (5:ℚ_[p]) := by
    simpa using (nonsquare_int (p := p) (a := 5) odd (by simpa using ns)).2
  refine SmallPlace.zero_left h hg w _ (t.known u (finitePlace p)) ?_
  rw [show H1pi _ _ (xs (finitePlace p)) = _ from t.rep_left _]
  rcases (inert_image_admissible h u.ref u.adm u.cv odd ns _).mp (local_mem τ x (finitePlace p))
    with z|z
  · exact z
  have e := i.localize (τ (finitePlace p))
  rw [z] at e
  exact (Twist.mark_ne n e).elim

include j
omit [Fintype J] in
theorem Table.real : ∑ c, t.c c .real = 0 :=
  SmallPlace.real_J h hg w ref₈ rows₈ u.ev j u.cert u.cov (τ .real) (t.known u .real)
    (t.mem_left .real)

include jf
theorem Table.primary_two (i : Hx) (s : dot (eps ∘ q) a = 0) :
    ∑ c, t.c c (finitePlace 2) = 0 := by
  refine SmallPlace.hh h hg w ref₈ rows₈ u.ev j _ jf (t.known u (finitePlace 2)) ?_
  rw [show H1pi _ _ (xs (finitePlace 2)) = _ from t.rep_left _]
  exact i.two h u.sp u.ref u.class40 s _ (local_mem τ x (finitePlace 2))

omit [Fintype J] in
theorem Table.five : ∑ c, t.c c (finitePlace 5) = 0 :=
  SmallPlace.hh h hg w ref₈ rows₈ u.ev j _ jf (t.known u (finitePlace 5))
    ((five_image h u.ref u.class40 _).mp (t.mem_left (finitePlace 5)))

omit [Fintype J] in
include odd ns in
theorem Table.inert : ∑ c, t.c c (finitePlace p) = 0 :=
  SmallPlace.hh h hg w ref₈ rows₈ u.ev j _ jf (t.known u (finitePlace p))
    ((inert_image_admissible h u.ref u.adm u.cv odd ns _).mp (t.mem_left (finitePlace p)))

end Survey
end
end CasselsRelations.Arith
