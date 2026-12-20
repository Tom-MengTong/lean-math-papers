module

public import CasselsArithmetic.SupportGenerators
public import CasselsArithmetic.DescendPair

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {n : ℕ}

/-- Turn the biadditive sum into the same type of bilinear form used by the
finite calculation. This does not put the form in the alternating subspace. -/
def asMix (B : Vec n →+ Vec n →+ F) : Mix n n :=
  (AddMonoidHom.mk' (fun x => (B x).toZModLinearMap 2) (by
    intro x y
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun (map_add B x y) z)).toZModLinearMap 2

theorem asMix_apply (B : Vec n →+ Vec n →+ F) (x y : Vec n) : asMix B x y = B x y := rfl

/-- In characteristic two the diagonal of a symmetric bilinear form is linear. -/
def diagonalBit (C : Mix n n) (h : ∀ x y, C x y = C y x) : Vec n →ₗ[F] F :=
  (AddMonoidHom.mk' (fun x => C x x) (by
    intro x y
    change C (x+y) (x+y) = C x x + C y y
    rw [map_add C x y,LinearMap.add_apply,map_add,map_add,h y x,
      add_assoc,← add_assoc (C x y) (C x y)]
    have k : ∀ b : F, b + b = 0 := by decide
    rw [k,zero_add])).toZModLinearMap 2

theorem diag_iff (C : Mix n n) (h : ∀ x y, C x y = C y x) :
    C ∈ alternating n ↔ ∀ i, C (unitVec i) (unitVec i) = 0 := by
  refine ⟨fun g i => g _, fun g => ?_⟩
  have z : diagonalBit C h = 0 := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact g i
  exact fun x => LinearMap.congr_fun z x

theorem mix_kernel {Q : Type} [AddCommGroup Q] (p : Vec n →+ Q)
    (s : Function.Surjective p) (B : Vec n →+ Vec n →+ F)
    (D : Q →+ Q →+ F) (e : ∀ x y, D (p x) (p y) = B x y) :
    Function.Injective D ↔ ∀ x, asMix B x = 0 ↔ p x = 0 := by
  rw [descended_injective_iff p s B D e,SetLike.ext_iff]
  apply forall_congr'
  intro x
  change (B x = 0 ↔ p x = 0) ↔ (asMix B x = 0 ↔ p x = 0)
  exact iff_congr ⟨fun a => LinearMap.ext (fun y => DFunLike.congr_fun a y),
    fun a => AddMonoidHom.ext (fun y => LinearMap.congr_fun a y)⟩ Iff.rfl

end
end CasselsRelations.Arith
