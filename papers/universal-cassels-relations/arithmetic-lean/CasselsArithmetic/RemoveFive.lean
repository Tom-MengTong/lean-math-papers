module

public import CasselsArithmetic.AllSupports

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {a b : ℚ} [(model a b).IsElliptic] {V : WeierstrassCurve ℚ} [V.IsElliptic]
    (φ : Isogeny V.toAffine (model a b).toAffine) (τ : Places)
    (t : OnlyTwo (W := model a b) (torsionT a b))
    (η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
    {J : Type} [Fintype J] {q : J → ℕ} {n : ℕ}

abbrev Reduced := (φ.selmerGroup (L := Loc) τ) ⧸
  pairSub (connecting (L := Loc) φ τ (torsionT a b)) (connecting_twice (L := Loc) φ τ t)

def readSel : φ.selmerGroup (L := Loc) τ →+ ScalarH ℚ :=
  (explicitCoeff1 _ _ η continuous_of_discreteTopology).comp
    (φ.selmerGroup (L := Loc) τ).subtype

theorem readSel_inj (i : Function.Bijective η) : Function.Injective (readSel φ τ η) :=
  fun _ _ e => Subtype.ext ((explicitCoeff1_bijective _ _ i).injective e)

theorem remove_mark {A : Type} [AddCommGroup A] (x b : A) (hb : b+b=0) :
    (↑(x-b) : A ⧸ pairSub b hb) = x := by
  change mk' (pairSub b hb) (x-b) = _
  rw [map_sub,mk'_apply,mk'_apply,show (↑b : A ⧸ pairSub b hb) = 0 from
    (eq_zero_iff _).mpr (Or.inr rfl),sub_zero]

theorem strip_five (d : φ.degree = 2) (i : Function.Bijective η) (k : marksFive φ η)
    (all : Exhausts q a b) (y : Reduced φ τ t) :
    ∃ c : φ.selmerGroup (L := Loc) τ, (c : Reduced φ τ t) = y ∧
      ∃ (A : F) (w : J → F) (u : ℚˣ), (u:ℚ) = scalar q A 0 w ∧ readSel φ τ η c = value u := by
  obtain ⟨c,rfl⟩ := mk_surjective y
  obtain ⟨v,z,hv,sf,eq⟩ := class_normal (readSel φ τ η c)
  have h := (selmer_places φ d t i τ hv (c := c.val) eq).mp c.property
  obtain ⟨A,C,w,rfl⟩ := all z sf h
  rcases binary C with rfl|rfl
  · exact ⟨c,rfl,A,w,v,hv,eq⟩
  obtain ⟨u,hu,_,h5⟩ := k
  let b₀ := connecting (L := Loc) φ τ (torsionT a b)
  refine ⟨c-b₀,remove_mark c b₀ (connecting_twice (L := Loc) φ τ t),A,w,v/u,?_,?_⟩
  · rw [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,hv,hu]
    simp only [scalar,mag,one_ne_zero,ite_false,ite_true,one_mul,Int.cast_mul,
      Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · rw [map_sub,eq,show readSel φ τ η b₀ = value u from h5]
    simp [value]

end
end CasselsRelations.Arith
