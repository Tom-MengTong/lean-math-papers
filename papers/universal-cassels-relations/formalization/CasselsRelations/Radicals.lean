module

public import CasselsRelations.Frame

@[expose] public section

/-! Bilinearity and disjointness for the split matrix. The separate form
used to prescribe the radical on the primary space works for every
embedding of H, including H = 0 and H = A. -/
namespace CasselsRelations.Frame
open LinearMap Module
noncomputable section
variable {n r : ℕ} {I : Type} [Fintype I]

def dotMap (I : Type) [Fintype I] : (I → F) →ₗ[F] Dual F (I → F) :=
  LinearMap.mk₂ F dot dot_add
    (by intros; simp [dot,Finset.mul_sum,mul_assoc]) dot_right
    (by intros; simp [dot,Finset.mul_sum,mul_left_comm])

/-- The pointwise formula R is a bilinear form in the original positions. -/
def rForm (L : Pair n →ₗ[F] (I → F)) :
    Positions n I →ₗ[F] Dual F (Positions n I) :=
  let e := (basisChange L).symm.toLinearMap
  let a := (fst F _ _).comp ((fst F _ _).comp e)
  let k := (snd F _ _).comp ((fst F _ _).comp e)
  let b := (snd F _ _).comp e
  (dotMap (Fin n)).compl₁₂ a k + (dotMap I).compl₁₂ b b

theorem rForm_apply (L : Pair n →ₗ[F] (I → F)) (x y : Positions n I) :
    rForm L x y = R L x y := rfl

theorem disjoint (L : Pair n →ₗ[F] (I → F)) :
    Disjoint (ker (rForm L)) (ker (rForm L).flip) := by
  apply Submodule.disjoint_def.mpr
  intro x h₁ h₂
  obtain ⟨a,rfl⟩ := (basisChange L).surjective x
  have left := (left_radical L a).mp fun y => DFunLike.congr_fun (mem_ker.mp h₁) y
  have right := (right_radical L a).mp fun y => DFunLike.congr_fun (mem_ker.mp h₂) y
  rw [show a = 0 from Prod.ext (Prod.ext left.1 right.1) left.2,map_zero]

def symplectic (k : ℕ) : Pair k →ₗ[F] Dual F (Pair k) :=
  let B := (dotMap (Fin k)).compl₁₂ (fst F _ _) (snd F _ _)
  B + B.flip

theorem symplectic_alt (k : ℕ) (x : Pair k) : symplectic k x x = 0 :=
  twice (dot x.1 x.2)

theorem symplectic_nondeg {k : ℕ} (x : Pair k) (h : ∀ y, symplectic k x y = 0) : x = 0 := by
  have f (y : Pair k) : dot x.1 y.2 + dot y.1 x.2 = 0 := h y
  apply Prod.ext
  · funext i
    simpa [dot,Pi.single_apply] using f (0,Pi.single i 1)
  · funext i
    simpa [dot,Pi.single_apply] using f (Pi.single i 1,0)

/-- Algebraic step preceding the application of the inert-prime lemma.
For the specified primary subspace there is an alternating form whose
radical is exactly that subspace. -/
theorem prescribed_radical (a : Vec r →ₗ[F] Vec n)
    (ha : Function.Injective a) (he : Even (n-r)) :
    ∃ B : Alt n, ker B.val = range a := by
  obtain ⟨k,hk⟩ := he
  have hd : finrank F (Vec n ⧸ range a) = finrank F (Pair k) := by
    have q := (range a).finrank_quotient_add_finrank
    rw [finrank_range_of_inj ha] at q
    simp only [Pair,Vec,finrank_prod,finrank_pi,Fintype.card_fin] at q ⊢
    omega
  let e := LinearEquiv.ofFinrankEq (R := F) _ _ hd
  let f := e.toLinearMap.comp (range a).mkQ
  have hf : Function.Surjective f := e.surjective.comp (range a).mkQ_surjective
  have zero (x : Vec n) : f x = 0 ↔ x ∈ range a := by
    change e ((range a).mkQ x) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨(symplectic k).compl₁₂ f f,fun x => symplectic_alt k (f x)⟩,?_⟩
  ext x
  rw [mem_ker,← zero]
  constructor
  · intro h
    apply symplectic_nondeg
    intro y
    obtain ⟨z,rfl⟩ := hf y
    exact DFunLike.congr_fun h z
  · intro h
    apply LinearMap.ext
    intro y
    change symplectic k (f x) (f y) = 0
    rw [h,map_zero]
    rfl

end
end CasselsRelations.Frame
