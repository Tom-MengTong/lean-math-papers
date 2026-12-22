import ZSTransport

/-! It suffices to compare marked entries. This deduction uses the actual
cohomological pairing, including its vanishing on point classes. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith
open TauCeti ContCohomology
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Split
set_option synthInstance.maxHeartbeats 90000
open FourSelmer.Pick
variable {ν : Bool} {l k : ℤ} {p d : ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    [(Pick.model ν l k p d).IsElliptic]
local notation "W" => Pick.model ν l k p d
variable {ρ : CasselsRelations.Arith.Places}

theorem basis_at (s : RowSize l k p d) (ν : Bool) :
    2*(d:ℚ)*leftShift ν l p ≠ 0 := by
  have a : l.natAbs ≠ 0 := fun e => s.lp (e.symm ▸ dvd_zero _)
  have b : l ≠ 0 := fun h => a (by rw [h]; rfl)
  rcases left_cases ν l p with h|h <;> simp [h,b,s.prime.ne_zero,s.nonzero]

abbrev actual (s : RowSize l k p d) (ν : Bool) [(Pick.model ν l k p d).IsElliptic]
    (ρ : CasselsRelations.Arith.Places) :=
  (splitBasis (M:=rightShift ν l k p) (basis_at s ν)).complete ρ

theorem vanish_left (u : Absolute.Complete W ρ) {x : Two W τ σ} (e : x ∈ torsionPart W τ σ) (y : Two W τ σ) :
    first u x y = 0 :=
  lifted_zero ρ u (Liftable.of_sha_zero (torsionPart_zero _ _ _ _ e)) y

private theorem other {A : Type} [AddCommGroup A] (b : A →+ A →+ ZMod 2)
    (x y : A) (e : b y x = 0) (a : ∀ z, b z z = 0) : b x y = 0 := by
  have h := a (x+y)
  rw [map_add b,AddMonoidHom.add_apply,map_add,map_add,e,a,a,zero_add,add_zero,add_zero] at h
  exact h

theorem vanish_right (u : Absolute.Complete W ρ) {y : Two W τ σ} (e : y ∈ torsionPart W τ σ) (x : Two W τ σ) :
    first u x y = 0 := by
  exact other (Absolute.pairing u) _ _ (vanish_left u e x)
    (Absolute.alternating u rfl rfl)

theorem read_pair (u : Absolute.Complete W ρ) {x y : Two W τ σ} {a b : markedSet τ σ ν l k p d}
    (h : cosetRep x a) (k : cosetRep y b) :
    first u x y = first u a.val b.val := by
  have e := vanish_left u h y
  have g := vanish_right u k a.val
  unfold first at *
  rw [map_sub,map_sub,AddMonoidHom.sub_apply,sub_eq_zero] at e
  rw [map_sub,map_sub,sub_eq_zero] at g
  exact e.trans g

def Matches (u : Absolute.Complete W ρ) (τ : QFinPlaces) (σ : QRealPlace) : Prop :=
  ∀ a b : markedSet τ σ ν l k p d, first u a.val b.val = pairingAt a b

theorem read_full (u : Absolute.Complete W ρ) (s : RowSize l k p d) (C : Covered τ σ ν l k p d)
    (m : Matches (ν:=ν) (l:=l) (k:=k) (p:=p) (d:=d) (ρ:=ρ) u τ σ) (x y : Two W τ σ) :
    first u x y = fullValue ν l k p d x y := by
  obtain ⟨a,h⟩ := C x
  obtain ⟨b,k⟩ := C y
  exact (read_pair u h k).trans ((m a b).trans (h.read s k).symm)

theorem test (u : Absolute.Complete W ρ) (C : Covered τ σ ν l k p d) (m : Matches (ν:=ν) (l:=l) (k:=k) (p:=p) (d:=d) (ρ:=ρ) u τ σ)
    (e : LiftFour.Exact W ρ) : LiftTest τ σ ν l k p d := by
  intro a
  rw [first_criterion ρ u e]
  constructor
  · exact fun h b => (m a b).symm.trans (h _)
  intro h y
  obtain ⟨b,k⟩ := C y
  exact (read_pair u (cosetRep.self a) k).trans ((m a b).trans (h b))

#print axioms read_full
#print axioms test
end FourSelmer.Split
