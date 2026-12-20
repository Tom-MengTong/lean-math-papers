module

public import CasselsArithmetic.ImageTest

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {A Q R : Type} [AddCommGroup A] [AddCommGroup Q] [AddCommGroup R]
  (q : A →+ Q) (s : Function.Surjective q) (B : A →+ A →+ R)
  (sym : ∀ x y, B x y = B y x) (kill : ∀ x, q x = 0 → B x = 0)

include s sym kill in
theorem pair_descends : ∃! D : Q →+ Q →+ R, ∀ x y, D (q x) (q y) = B x y := by
  have k : q.ker ≤ B.ker := fun x hx => kill x hx
  let L := q.liftOfSurjective s ⟨B,k⟩
  have l (x : A) : L (q x) = B x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨B,k⟩ x
  have j : q.ker ≤ L.flip.ker := by
    intro x hx
    apply AddMonoidHom.mem_ker.mpr
    apply AddMonoidHom.ext
    intro a
    obtain ⟨y,rfl⟩ := s a
    change L (q y) x = 0
    rw [l,sym,kill x hx]
    rfl
  let D := q.liftOfSurjective s ⟨L.flip,j⟩
  have d (x : A) : D (q x) = L.flip x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨L.flip,j⟩ x
  have f (x y : A) : D.flip (q x) (q y) = B x y := by
    change D (q y) (q x) = _
    rw [d,AddMonoidHom.flip_apply,l]
  refine ⟨D.flip,f,fun T h => ?_⟩
  apply AddMonoidHom.ext
  intro a
  obtain ⟨x,rfl⟩ := s a
  apply AddMonoidHom.ext
  intro b
  obtain ⟨y,rfl⟩ := s b
  exact (h x y).trans (f x y).symm

variable (D : Q →+ Q →+ R) (e : ∀ x y, D (q x) (q y) = B x y)

include s sym e in
theorem descended_symmetric (a b : Q) : D a b = D b a := by
  obtain ⟨x,rfl⟩ := s a
  obtain ⟨y,rfl⟩ := s b
  rw [e,e,sym]

include s e in
theorem descended_zero_iff (x : A) : D (q x) = 0 ↔ B x = 0 := by
  constructor
  · intro h
    apply AddMonoidHom.ext
    intro y
    exact (e x y).symm.trans (DFunLike.congr_fun h (q y))
  · intro h
    apply AddMonoidHom.ext
    intro b
    obtain ⟨y,rfl⟩ := s b
    exact (e x y).trans (DFunLike.congr_fun h y)

include s e in
theorem descended_injective_iff : Function.Injective D ↔ B.ker = q.ker := by
  constructor
  · intro h
    exact SetLike.ext fun x => (descended_zero_iff q s B D e x).symm.trans
      (map_eq_zero_iff D h)
  · intro h
    apply (injective_iff_map_eq_zero D).mpr
    intro a ha
    obtain ⟨x,rfl⟩ := s a
    exact (SetLike.ext_iff.mp h x).mp ((descended_zero_iff q s B D e x).mp ha)

end
end CasselsRelations.Arith
