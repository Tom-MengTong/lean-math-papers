module

public import CasselsArithmetic.SurveySupport
public import CasselsArithmetic.SurveySmall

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

variable {p : ℕ} [pp : Fact p.Prime] (odd : 2 < p) (np : p ≠ 5) (out : ¬p ∣ D)
include odd np out

theorem Table.old_kk (i : Kx) (i' : Ky) :
    ∑ c, MS.finiteInv (t.c c) ⟨p,pp.out⟩ =
      into ((∑ c, Trace.M p (b c)) *
        (dot (fun i => nb (q i) p) a * dot (fun i => nb (q i) p) a')) := by
  by_cases sp : IsSquare (5:ZMod p)
  case neg =>
    erw [t.finite_value (p := p),t.kernel_inert u odd sp i,map_zero,
      (u.inert_vanish sp).1,zero_mul,map_zero]
  have split := EveryPlace.at_split odd np sp
  let place := finitePlace p
  obtain ⟨σ,tame⟩ := ResiduePair.inertia_choice odd
  obtain ⟨φ,gen⟩ := inert_generates ℚ_[p]
  have e := i.old h hg u.sp t.ex (τ place) odd gen split (u.avoid out)
  have e' := i'.old h hg u.sp t.ey (τ place) odd gen split (u.avoid out)
  have v := OldAt.kk h hg (τ place) odd np out u.ref tame gen w u.cert u.ev
    u.cv u.cov u.adm split (t.known u place) (t.mem_left place) (t.mem_right place)
    (project_at (τ := τ) place t.ξ φ) (project_at (τ := τ) place t.ζ φ)
    e.1 e'.1
  erw [e.2,e'.2] at v
  exact (t.finite_value _).trans v

include j in
theorem Table.old_kh (i : Kx) (i' : Hy) :
    ∑ c, MS.finiteInv (t.c c) ⟨p,pp.out⟩ =
      into ((∑ c, Trace.orient p (b c)) *
        (dot (fun i => nb (q i) p) a * dot (nb p ∘ q) a')) := by
  by_cases sp : IsSquare (5:ZMod p)
  case neg =>
    erw [t.finite_value (p := p),t.kernel_inert u odd sp i,map_zero,
      (u.inert_vanish sp).2.1,zero_mul,map_zero]
  have split := EveryPlace.at_split odd np sp
  let place := finitePlace p
  obtain ⟨σ,tame⟩ := ResiduePair.inertia_choice odd
  obtain ⟨φ,gen⟩ := inert_generates ℚ_[p]
  have e := i.old h hg u.sp t.ex (τ place) odd gen split (u.avoid out)
  have e' := i'.old u.sp t.ey (τ place) odd gen (u.avoid out)
  have v := OldAt.kh h hg (τ place) odd np out u.ref tame gen w u.cert u.ev
    u.cv u.cov u.adm split (t.known u place) (t.mem_left place) (t.mem_right place)
    (project_at (τ := τ) place t.ξ φ) (project_at (τ := τ) place t.ζ φ) j
    e.1
  erw [e.2,e'] at v
  exact (t.finite_value _).trans v

include j z in
theorem Table.old_hh (i : Hx) (i' : Hy) :
    ∑ c, MS.finiteInv (t.c c) ⟨p,pp.out⟩ =
      into ((∑ c, Trace.W p (b c)) *
        (dot (nb p ∘ q) a * dot (nb p ∘ q) a')) := by
  by_cases sp : IsSquare (5:ZMod p)
  case neg =>
    erw [t.finite_value (p := p),t.inert u j (u.middle j z) odd sp,map_zero,
      (u.inert_vanish sp).2.2,zero_mul,map_zero]
  have split := EveryPlace.at_split odd np sp
  let place := finitePlace p
  obtain ⟨σ,tame⟩ := ResiduePair.inertia_choice odd
  obtain ⟨φ,gen⟩ := inert_generates ℚ_[p]
  have e := i.old u.sp t.ex (τ place) odd gen (u.avoid out)
  have e' := i'.old u.sp t.ey (τ place) odd gen (u.avoid out)
  have v := OldAt.hh h hg (τ place) odd np out u.ref tame gen w u.cert u.ev
    u.cv u.cov u.adm split (t.known u place) (t.mem_left place) (t.mem_right place)
    (project_at (τ := τ) place t.ξ φ) (project_at (τ := τ) place t.ζ φ) j
    (u.orient_zero odd np z)
  erw [e,e'] at v
  exact (t.finite_value _).trans v

end Survey
end
end CasselsRelations.Arith
