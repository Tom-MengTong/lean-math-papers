module

public import CasselsArithmetic.SurveySupport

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

theorem Table.moving_kk (i : Kx) (i' : Ky) (a₀ : J) :
    ∑ c, MS.finiteInv (t.c c) ⟨q a₀,u.sp.pr a₀⟩ =
      into (LocalEight.left o b (q a₀) * (a a₀ * a' a₀)) := by
  let _ : Fact (q a₀).Prime := ⟨u.sp.pr a₀⟩
  let place := finitePlace (q a₀)
  have odd : 2 < q a₀ := by have := u.sp.large a₀; omega
  have dv := u.sp.dv a₀
  obtain ⟨σ,tame⟩ := ResiduePair.inertia_choice odd
  obtain ⟨φ,gen⟩ := inert_generates ℚ_[q a₀]
  have e := i.tame h hg u.sp t.ex (τ place) tame odd (u.no_five a₀) a₀ rfl
  have e' := i'.tame h hg u.sp t.ey (τ place) tame odd (u.no_five a₀) a₀ rfl
  have v := LocalEight.moving_kk h hg w ref₈ rows₈ u.ev (τ place)
    odd (u.no_five a₀) tame gen u.sp.sf dv u.cert u.cov (u.fresh dv) (u.sq a₀)
    (t.known u place) (t.mem_left place)
    (project_at (τ := τ) place t.ξ σ) (project_at (τ := τ) place t.ζ σ) e.1 e'.1
  erw [e.2,e'.2] at v
  exact (t.finite_value _).trans v

include j in
theorem Table.moving_kh (i : Kx) (i' : Hy) (a₀ : J) :
    ∑ c, MS.finiteInv (t.c c) ⟨q a₀,u.sp.pr a₀⟩ =
      into (LocalEight.linear o (Trace.H o b) (q a₀) * (a a₀ * a' a₀)) := by
  let _ : Fact (q a₀).Prime := ⟨u.sp.pr a₀⟩
  let place := finitePlace (q a₀)
  have odd : 2 < q a₀ := by have := u.sp.large a₀; omega
  have dv := u.sp.dv a₀
  obtain ⟨σ,tame⟩ := ResiduePair.inertia_choice odd
  obtain ⟨φ,gen⟩ := inert_generates ℚ_[q a₀]
  have e := i.tame h hg u.sp t.ex (τ place) tame odd (u.no_five a₀) a₀ rfl
  have e' := i'.tame u.sp t.ey (τ place) tame odd a₀ rfl
  have v := LocalEight.moving_kh h hg w ref₈ rows₈ u.ev j (τ place)
    odd (u.no_five a₀) tame gen u.sp.sf dv u.cert u.cov (u.fresh dv) (u.sq a₀)
    (t.known u place) (t.mem_left place)
    (project_at (τ := τ) place t.ξ σ) (project_at (τ := τ) place t.ζ σ) e.1
  erw [e.2,e'] at v
  exact (t.finite_value _).trans v

include j z in
theorem Table.moving_hh (i : Hx) (i' : Hy) (a₀ : J) :
    ∑ c, MS.finiteInv (t.c c) ⟨q a₀,u.sp.pr a₀⟩ =
      into (LocalEight.right o b (q a₀) * (a a₀ * a' a₀)) := by
  let _ : Fact (q a₀).Prime := ⟨u.sp.pr a₀⟩
  let place := finitePlace (q a₀)
  have odd : 2 < q a₀ := by have := u.sp.large a₀; omega
  have dv := u.sp.dv a₀
  obtain ⟨σ,tame⟩ := ResiduePair.inertia_choice odd
  obtain ⟨φ,gen⟩ := inert_generates ℚ_[q a₀]
  have e := i.tame u.sp t.ex (τ place) tame odd a₀ rfl
  have e' := i'.tame u.sp t.ey (τ place) tame odd a₀ rfl
  have v := LocalEight.moving_hh h hg w ref₈ rows₈ u.ev j (τ place)
    odd (u.no_five a₀) tame gen u.sp.sf dv u.cert u.cov (u.fresh dv) (u.sq a₀) z
    (t.known u place) (t.mem_left place)
    (project_at (τ := τ) place t.ξ σ) (project_at (τ := τ) place t.ζ σ)
  erw [e,e'] at v
  exact (t.finite_value _).trans v

end Survey
end
end CasselsRelations.Arith
