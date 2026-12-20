module

public import CasselsArithmetic.Onto

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology
namespace Balance
open Primes CasselsRelations.Frame
open Isogeny.Hom (ofIsogeny)
variable {a b : ℚ} [(model a b).IsElliptic] {V : WeierstrassCurve ℚ} [V.IsElliptic]
    (φ : Isogeny V.toAffine (model a b).toAffine) (τ : Places)
    (t : OnlyTwo (W := model a b) (torsionT a b))
    {η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}
    {J : Type} [Fintype J] {D n : ℕ} {q l : J → ℕ}

set_option maxHeartbeats 780000

/-- Transport a basis of the normalized scalar test to the entire
isogeny Selmer group modulo the rational connecting class. -/
theorem reduced (s : SplitData D q l) (d : φ.degree = 2)
    (j : Function.Bijective η) (f : marksFive φ η) (ex : Exhausts q a b)
    (u : Vec n →ₗ[F] (J → F)) (inj : Function.Injective u)
    (α : (J → F) → F) (add : ∀ w z, α (w+z) = α w + α z)
    (e : ∀ w A, everywhere a b (scalar q A 0 w) ↔ A = α w ∧ ∃ x, u x = w) :
    FullFamily φ τ t η u (fun x => α (u x)) q := by
  refine full_family _ _ _ _ _ _ d j f ex ?_ ?_
  · refine pure_family _ _ _ _ _ _ s j f (map_add u) (fun x y => ?_) ?_ ?_
    · rw [map_add,add]
    · exact fun x eq => inj (eq.trans (map_zero u).symm)
    · exact fun x => (inSelmer_iff φ d t j τ _).mpr ((e _ _).mpr ⟨rfl,x,rfl⟩)
  intro A w hw
  obtain ⟨rfl,x,rfl⟩ := (e _ _).mp hw
  exact ⟨x,rfl,rfl⟩

end Balance
end
end CasselsRelations.Arith
