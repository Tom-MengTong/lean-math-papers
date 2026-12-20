module

public import CasselsArithmetic.LocalSelmer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

/-- One copy of ℝ and all p-adic fields, regarded as one local family. -/
inductive Place
  | real
  | finite (p : ℕ) (hp : p.Prime)

def Loc : Place → Type
  | .real => ℝ
  | .finite p h => let _ : Fact p.Prime := ⟨h⟩; ℚ_[p]

scoped instance locField : (v : Place) → Field (Loc v)
  | .real => inferInstanceAs (Field ℝ)
  | .finite p h => let _ : Fact p.Prime := ⟨h⟩; inferInstanceAs (Field ℚ_[p])

scoped instance locZero : (v : Place) → CharZero (Loc v)
  | .real => inferInstanceAs (CharZero ℝ)
  | .finite p h => let _ : Fact p.Prime := ⟨h⟩; inferInstanceAs (CharZero ℚ_[p])

abbrev Places := (v : Place) → SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (Loc v)

def chosenPlaces : Places := fun _ => IsSepClosed.lift

variable {a b : ℚ} [(model a b).IsElliptic] {V : WeierstrassCurve ℚ} [V.IsElliptic]
  (φ : Isogeny V.toAffine (model a b).toAffine)
  (d : φ.degree = 2) (t : OnlyTwo (W := model a b) (torsionT a b))
  {η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}
  (j : Function.Bijective η) (τ : Places)

theorem loc_tests (z : ℤ) : (∀ v : Place, hit a b (z : Loc v)) ↔ everywhere a b z := by
  constructor
  · intro h
    exact ⟨h .real,fun p _ => h (.finite p Fact.out)⟩
  · rintro ⟨i,h⟩ (_|⟨p,hp⟩)
    · exact i
    · let _ : Fact p.Prime := ⟨hp⟩
      exact h p

include d t j in
theorem selmer_places {c : H1 (AbsoluteGaloisGroup ℚ) (ofIsogeny φ).KerCoeff}
    {u : ℚˣ} {z : ℤ} (m : (u:ℚ) = z)
    (e : explicitCoeff1 _ _ η continuous_of_discreteTopology c = value u) :
    c ∈ φ.selmerGroup (L := Loc) τ ↔ everywhere a b z := by
  refine (φ.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap (L := Loc) τ).trans
    (Iff.trans ?_ (loc_tests z))
  apply forall_congr'
  intro v
  have h := local_selmer φ d t j e (τ v)
  rw [m,map_intCast] at h
  exact h

/-- There is a unique Selmer class with this scalar readout. -/
def inSelmer (η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
    (z : ℤ) : Prop :=
  ∃ u : ℚˣ, (u:ℚ) = z ∧ ∃! c : φ.selmerGroup (L := Loc) τ,
    explicitCoeff1 _ _ η continuous_of_discreteTopology c.val = value u

include d t j in
theorem inSelmer_iff (z : ℤ) :
    inSelmer φ τ η z ↔ everywhere a b z := by
  have bij := explicitCoeff1_bijective _ _ j
  constructor
  · rintro ⟨u,m,c,h,_⟩
    exact (selmer_places φ d t j τ m h).mp c.property
  · intro h
    have nz : (z:ℚ) ≠ 0 := by
      obtain ⟨v,f,_⟩ := h.1
      have p : (z:ℝ) ≠ 0 := f ▸ v.ne_zero
      exact_mod_cast p
    let u : ℚˣ := Units.mk0 z nz
    obtain ⟨c,k⟩ := bij.surjective (value u)
    have m : (u:ℚ) = z := rfl
    refine ⟨u,m,⟨c,(selmer_places φ d t j τ m k).mpr h⟩,k,?_⟩
    exact fun _ e => Subtype.ext (bij.injective (e.trans k.symm))

end
end CasselsRelations.Arith
