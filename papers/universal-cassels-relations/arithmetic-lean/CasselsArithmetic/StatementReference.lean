module

public import CasselsArithmetic.StatementMove

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Statement
open Primes CasselsRelations.Frame Blocks42 Atlas Module LinearMap
variable {I P : Type} [Fintype I] [Fintype P] {o : Old P}
    {b : I → Row} {D : ℕ} {g : Closure} {τ : Places}
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 60000

variable (t : Data o b D g τ)
local notation "U" => I → F

variable (t' : Data o b D g τ)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2

/-- The canonical change of reference for the same list, square root
and local embeddings. -/
def change : V t ≃ₗ[F] V t' :=
  let e : V t ≃+ V t' := ((forget t).trans (Atlas.identify t t'.ref)).trans (forget t').symm
  LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 2) e.bijective

omit [Fintype I] in
theorem change_apply (x : S) :
    change t t' ((forget t).symm (Atlas.project t x)) =
      (forget t').symm (Atlas.project t' (move t t'.ref x)) := rfl

/-- Every member, hence every sum of the forms, is carried to the
corresponding one by this single linear identification. -/
theorem independence (u : U) (x y : V t) :
    Φ t' u (change t t' x) (change t t' y) = Φ t u x y := by
  obtain ⟨v,rfl⟩ := (forget t).symm.surjective x
  obtain ⟨w,rfl⟩ := (forget t).symm.surjective y
  obtain ⟨a,rfl⟩ := Atlas.onto t v
  obtain ⟨d,rfl⟩ := Atlas.onto t w
  rw [change_apply,change_apply,Statement.apply,Statement.apply]
  simp only [AddEquiv.apply_symm_apply,Atlas.pull,atPair_apply]
  apply Finset.sum_congr rfl
  intro i _
  unfold native
  rw [compose,compose]

theorem same_kernel : ker (Φ t) = ker (Φ t') := by
  apply Submodule.ext
  intro u
  rw [mem_ker,mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := (change t t').surjective x
    obtain ⟨w,rfl⟩ := (change t t').surjective y
    rw [independence,h]
    rfl
  intro h
  exact LinearMap.ext fun x => LinearMap.ext fun y =>
    (independence t t' u x y).symm.trans
      (LinearMap.congr_fun (LinearMap.congr_fun h _) _)

end Statement
end
end CasselsRelations.Arith
