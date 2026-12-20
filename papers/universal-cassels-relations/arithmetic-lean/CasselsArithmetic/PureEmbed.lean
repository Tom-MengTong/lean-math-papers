module

public import CasselsArithmetic.ScalarInject

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {a b : ℚ} [(model a b).IsElliptic] {V : WeierstrassCurve ℚ} [V.IsElliptic]
    (φ : Isogeny V.toAffine (model a b).toAffine) (τ : Places)
    (t : OnlyTwo (W := model a b) (torsionT a b))
    (η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
    {J : Type} [Fintype J] {q g : J → ℕ} {D n : ℕ}
    (w : Vec n → J → F) (a₀ : Vec n → F)

/-- The lifts in the full isogeny Selmer group are additive. They remain
injective in its quotient by the rational torsion image. -/
def PureFamily (q : J → ℕ) : Prop :=
  ∃ l : Vec n →+ φ.selmerGroup (L := Loc) τ,
    (∀ x, ∃ u : ℚˣ, (u:ℚ) = scalar q (a₀ x) 0 (w x) ∧
      explicitCoeff1 _ _ η continuous_of_discreteTopology (l x).val = value u) ∧
    Function.Injective ((QuotientAddGroup.mk' (pairSub
      (connecting (L := Loc) φ τ (torsionT a b)) (connecting_twice (L := Loc) φ τ t))).comp l)

theorem pure_family (s : SplitData D q g) (j : Function.Bijective η)
    (k : marksFive φ η)
    (add : ∀ x y, w (x+y) = w x + w y) (add' : ∀ x y, a₀ (x+y) = a₀ x + a₀ y)
    (inj : ∀ x, w x = 0 → x = 0)
    (ok : ∀ x, inSelmer φ τ η (scalar q (a₀ x) 0 (w x))) :
    PureFamily φ τ t η w a₀ q := by
  have b₀ := explicitCoeff1_bijective _ _ j
  have read (x : Vec n) : ∃ u : ℚˣ, (u:ℚ) = scalar q (a₀ x) 0 (w x) ∧
      ∃ c : φ.selmerGroup (L := Loc) τ,
        explicitCoeff1 _ _ η continuous_of_discreteTopology c.val = value u := by
    obtain ⟨u,m,h⟩ := ok x
    exact ⟨u,m,h.exists⟩
  choose u m c h using read
  have law (x y : Vec n) : c (x+y) = c x + c y := by
    apply Subtype.ext
    apply b₀.injective
    rw [AddSubgroup.coe_add,map_add,h,h,h]
    have e : value (u x) + value (u y) = value (u x * u y) := by simp [value]
    rw [e,value_eq_square,Units.val_mul,m,m,m,add,add']
    exact_mod_cast scalar_add q (a₀ x) (a₀ y) (w x) (w y)
  let l := AddMonoidHom.mk' c law
  refine ⟨l,fun x => ⟨u x,m x,h x⟩,?_⟩
  rw [injective_iff_map_eq_zero]
  intro x ex
  apply inj
  have z : c x = 0 ∨ c x = connecting (L := Loc) φ τ (torsionT a b) :=
    (QuotientAddGroup.eq_zero_iff (N := pairSub (connecting (L := Loc) φ τ (torsionT a b))
      (connecting_twice (L := Loc) φ τ t)) (c x)).mp ex
  have f := (h x).symm
  rcases z with z|z
  · rw [z,AddSubgroup.coe_zero,map_zero] at f
    exact support_zero s _ _ (m x) (v := 1) (Or.inl rfl) (by simpa [value] using f)
  · obtain ⟨v,p,_,ev⟩ := k
    rw [z] at f
    exact support_zero s _ _ (m x) (Or.inr p) (f.trans ev)

end
end CasselsRelations.Arith
