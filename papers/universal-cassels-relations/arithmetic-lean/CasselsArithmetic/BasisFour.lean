module

public import CasselsArithmetic.LocalPoint

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

/-- A basis modulo four can be detected on the three nonzero points killed by two. -/
abbrev Plane4 := ZMod 4 × ZMod 4

variable {M : Type} [AddCommGroup M]
def axis4 (x : M) (h : (4:ℕ) • x = 0) : ZMod 4 →+ M :=
  ZMod.lift 4 ⟨zmultiplesHom M x,by change ((4:ℕ) : ℤ) • x = 0;exact (natCast_zsmul x 4).trans h⟩

theorem axis4_apply (x : M) (h : (4:ℕ) • x = 0) (n : ℕ) :
    axis4 x h n = n • x := by
  rw [← Int.cast_natCast,axis4,ZMod.lift_coe]
  exact natCast_zsmul x n

theorem four_inj (f : Plane4 →+ M)
    (a : f (2,0) ≠ 0) (b : f (0,2) ≠ 0) (c : f (2,2) ≠ 0) : Function.Injective f := by
  have choose : ∀ x : Plane4, x ≠ 0 →
      (x = (2,0) ∨ x = (0,2) ∨ x = (2,2)) ∨
      (x+x = (2,0) ∨ x+x = (0,2) ∨ x+x = (2,2)) := by decide
  have nz (x : Plane4) (h : x = (2,0) ∨ x = (0,2) ∨ x = (2,2)) : f x ≠ 0 := by
    rcases h with rfl|rfl|rfl <;> assumption
  intro x y e
  have eq : f (x-y) = 0 := by rw [map_sub,e,sub_self]
  by_contra ne
  rcases choose (x-y) (sub_ne_zero.mpr ne) with h|h
  · exact nz _ h eq
  · exact nz _ h (by rw [map_add,eq,zero_add])

structure Frame4 (M : Type) [AddCommGroup M] where
  x : M
  y : M
  fx : (4:ℕ) • x = 0
  fy : (4:ℕ) • y = 0
  px : x+x ≠ 0
  py : y+y ≠ 0
  t : (x+x)+(y+y) ≠ 0
  card : Nat.card M = 16

namespace Frame4
variable (f : Frame4 M)
def matrix : Plane4 →+ M := (axis4 f.x f.fx).coprod (axis4 f.y f.fy)

theorem at_nat (i j : ℕ) : f.matrix (i,j) = i • f.x + j • f.y := by
  simp only [matrix,AddMonoidHom.coprod_apply,axis4_apply]

def equiv : Plane4 ≃+ M := AddEquiv.ofBijective f.matrix (by
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [f.card];decide)
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨four_inj f.matrix ?_ ?_ ?_,?_⟩
  · simpa using (show f.matrix ((↑(2:ℕ)),↑(0:ℕ)) ≠ 0 by
      rw [at_nat,zero_smul,add_zero,two_smul]; exact f.px)
  · simpa using (show f.matrix ((↑(0:ℕ)),↑(2:ℕ)) ≠ 0 by
      rw [at_nat,zero_smul,zero_add,two_smul]; exact f.py)
  · simpa using (show f.matrix ((↑(2:ℕ)),↑(2:ℕ)) ≠ 0 by
      rw [at_nat,two_smul,two_smul]; exact f.t)
  · rw [f.card,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card])

variable {N : Type} [AddCommGroup N] (g : Frame4 N)
def compare : M ≃+ N := f.equiv.symm.trans g.equiv

theorem compare_nat (i j : ℕ) : f.compare g (i • f.x + j • f.y) = i • g.x + j • g.y := by
  rw [← f.at_nat,← g.at_nat]
  change g.equiv (f.equiv.symm (f.equiv _)) = g.equiv _
  rw [AddEquiv.symm_apply_apply]

theorem compare_x : f.compare g f.x = g.x := by simpa using compare_nat f g 1 0
theorem compare_y : f.compare g f.y = g.y := by simpa using compare_nat f g 0 1

theorem compare_action {G : Type} [Group G] [DistribMulAction G M] [DistribMulAction G N]
    (σ : G) (hx : f.compare g (σ • f.x) = σ • g.x) (hy : f.compare g (σ • f.y) = σ • g.y)
    (z : M) : f.compare g (σ • z) = σ • f.compare g z := by
  obtain ⟨⟨i,j⟩,rfl⟩ := f.equiv.surjective z
  change f.compare g (σ • f.matrix (i,j)) = σ • f.compare g (f.matrix (i,j))
  have h : f.matrix (i,j) = i.val • f.x + j.val • f.y := by simpa using f.at_nat i.val j.val
  rw [h,compare_nat,smul_add,smul_add,smul_comm σ i.val,smul_comm σ j.val,
    smul_comm σ i.val,smul_comm σ j.val,map_add,map_nsmul,map_nsmul,hx,hy]
end Frame4

end
end CasselsRelations.Arith
