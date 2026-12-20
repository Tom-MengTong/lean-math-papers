module

public import CasselsArithmetic.StatementForm

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Statement
open Module LinearMap
variable {U : Type} [AddCommGroup U] [Module F U] {T : Family U} {A : Flag U}
set_option maxHeartbeats 240000

/-- Use one fixed entry to separate one vector from a subspace. -/
theorem distinguish (L : Submodule F U) {u : U} (h : u ∉ L)
    {B : Type} (i : B) : ∃ p : U →ₗ[F] (B → F), L ≤ ker p ∧ p u ≠ 0 := by
  have e : L.mkQ u ≠ 0 := mt (Submodule.Quotient.mk_eq_zero _).mp h
  obtain ⟨z,w⟩ := Projective.exists_dual_eq_one F e
  refine ⟨(z.comp L.mkQ).smulRight (1 : B → F),?_,?_⟩
  · intro v hv
    have a : L.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
    simp [mem_ker,a]
  change z (L.mkQ u) • (1 : B → F) ≠ 0
  rw [w,one_smul]
  exact fun f => one_ne_zero (α:=F) (congrFun f i)

/-- In every even dimension at least four we can take n = r. Each
of the three blocks then has an entry available for separation. -/
theorem detect_even (e : Realization A T) {m : ℕ} (h : 2 ≤ m)
    {u : U} (v : u ∉ A.J₁) : (Detect T (m+m) u).Infinite := by
  let i : Fin m := ⟨0,by omega⟩
  let s : Slot m := ⟨⟨1,by omega⟩,⟨0,by simp⟩⟩
  have f := e m m le_rfl (by simp)
  by_cases a : u ∈ A.J
  · by_cases b : u ∈ A.J₀
    · obtain ⟨p,hp,w⟩ := distinguish A.J₁ v s
      apply (f 0 0 p (by simp) (by simp) hp).mono
      rintro D ⟨S,t,_,_,z⟩
      refine ⟨m,m,S,rfl,t,fun q => w ?_⟩
      rw [← z _ b,q]
      rfl
    obtain ⟨p,hp,w⟩ := distinguish A.J₀ b (i,i)
    apply (f 0 p 0 (by simp) hp (by simp)).mono
    rintro D ⟨S,t,_,z,_⟩
    refine ⟨m,m,S,rfl,t,fun q => w ?_⟩
    rw [← z _ a,q]
    rfl
  obtain ⟨p,hp,w⟩ := distinguish A.J a s
  apply (f p 0 0 hp (by simp) (by simp)).mono
  rintro D ⟨S,t,z,_,_⟩
  refine ⟨m,m,S,rfl,t,fun q => w ?_⟩
  rw [← z,q]
  rfl

end Statement
end
end CasselsRelations.Arith
