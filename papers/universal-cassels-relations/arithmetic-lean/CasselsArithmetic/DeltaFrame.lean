module

public import CasselsArithmetic.DeltaEight

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] {X Y Z : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K
local notation "C" => Z1 G (X.TorsionCoeff 2)

abbrev Plane8 := ZMod 8 × ZMod 8

def twice4 := axis4 (2 : ZMod 8) (by decide)
def double : Plane4 →+ Plane8 := twice4.prodMap twice4

theorem double_nat (i j : ℕ) :
    double (i,j) = (i • (2 : ZMod 8),j • (2 : ZMod 8)) := by
  exact Prod.ext (axis4_apply (2:ZMod 8) (by decide) i) (axis4_apply (2:ZMod 8) (by decide) j)

theorem double_injective : Function.Injective double := by
  have h : Function.Injective twice4 := by
    intro a b e
    have f (i : ZMod 4) : twice4 i = i.val • (2:ZMod 8) := by
      simpa [twice4] using (axis4_apply (2:ZMod 8) (by decide) i.val)
    rw [f,f] at e
    exact (by decide : ∀ i j : ZMod 4, i.val • (2:ZMod 8) = j.val • (2:ZMod 8) → i=j) a b e
  exact fun _ _ e => Prod.ext (h (congrArg Prod.fst e)) (h (congrArg Prod.snd e))

theorem double_range (x : Plane8) : ∃ y, double y = (2:ℕ) • x := by
  obtain ⟨i,j⟩ := x
  refine ⟨(i.val,j.val),?_⟩
  rw [double_nat]
  exact Prod.ext ((by decide : ∀ t : ZMod 8, t.val • (2:ZMod 8) = (2:ℕ) • t) i)
    ((by decide : ∀ t : ZMod 8, t.val • (2:ZMod 8) = (2:ℕ) • t) j)

theorem twice_test {M : Type} [AddCommGroup M] (f : Plane8 →+ M)
    (j : Function.Injective (f.comp double)) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x e
  obtain ⟨y,t⟩ := double_range x
  have z : y = 0 := by
    apply j
    rw [map_zero,AddMonoidHom.comp_apply,t,map_nsmul,e,smul_zero]
  rw [z,map_zero] at t
  have half : ∀ x : Plane8, 0 = (2:ℕ) • x → ∃ u : Plane8, (2:ℕ) • u = x := by
    rintro ⟨a,b⟩ h
    have H : ∀ i : ZMod 8, 0 = (2:ℕ) • i → ∃ u : ZMod 8, (2:ℕ) • u = i := by decide
    obtain ⟨u,r⟩ := H a (congrArg Prod.fst h)
    obtain ⟨v,s⟩ := H b (congrArg Prod.snd h)
    exact ⟨(u,v),Prod.ext r s⟩
  obtain ⟨w,r⟩ := half x t
  obtain ⟨u,s⟩ := double_range w
  have hu : u = 0 := by
    apply j
    rw [map_zero,AddMonoidHom.comp_apply,s,r,e]
  rw [← r,← s,hu,map_zero]

variable {M : Type} [AddCommGroup M]

def axis8 (p : M) (h : (8:ℕ) • p = 0) : ZMod 8 →+ M :=
  ZMod.lift 8 ⟨zmultiplesHom _ p,by
    change ((8:ℕ):ℤ) • p = 0
    exact (natCast_zsmul p 8).trans h⟩

theorem axis8_two (p : M) (h : (8:ℕ) • p = 0) : axis8 p h 2 = (2:ℕ) • p := by
  have f (i : ℕ) : axis8 p h (i : ZMod 8) = i • p := by
    rw [← Int.cast_natCast,axis8,ZMod.lift_coe]
    exact natCast_zsmul p i
  simpa using f 2

theorem plane_extension (e : Plane4 →+ M) (j : Function.Injective e)
    (card : Nat.card M = 64) (kill : ∀ p : M, (8:ℕ) • p = 0)
    (sqrt : ∀ z, ∃ p, (2:ℕ) • p = e z) :
    ∃ A : Plane8 ≃+ M, ∀ z, A (double z) = e z := by
  obtain ⟨p,hp⟩ := sqrt (1,0)
  obtain ⟨q,hq⟩ := sqrt (0,1)
  let f := (axis8 p (kill p)).coprod (axis8 q (kill q))
  have g : f.comp double = e := by
    apply AddMonoidHom.ext
    rintro ⟨i,j⟩
    have t : (i,j) = i.val • ((1,0):Plane4) + j.val • ((0,1):Plane4) := by
      ext <;> simp
    rw [AddMonoidHom.comp_apply,← ZMod.natCast_zmod_val i,← ZMod.natCast_zmod_val j,
      double_nat]
    simp only [ZMod.natCast_zmod_val,f,AddMonoidHom.coprod_apply,map_nsmul,axis8_two,hp,hq]
    rw [← map_nsmul,← map_nsmul,← map_add,← t]
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [card];decide)
  have b : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨twice_test f (g.symm ▸ j),by rw [card,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]⟩
  exact ⟨AddEquiv.ofBijective f b,fun z => DFunLike.congr_fun g z⟩

end Delta
end
end CasselsRelations.Arith
