import NVPath

/-! Full rational two-torsion and the Galois criterion for a cyclic
four-isogeny. These use geometric torsion points, before taking local conditions. -/
open TauCeti WeierstrassCurve
noncomputable section
namespace FourSelmer.Twist
variable {K : Type} [Field K] (W : WeierstrassCurve K)

def Split : Prop :=
  ∀ x : W.PointCoeff, (2:ℕ) • x = 0 → ∀ σ : AbsoluteGaloisGroup K, σ • x = x

def NoLine : Prop :=
  ∀ x : W.PointCoeff, (4:ℕ) • x = 0 →
    (∀ σ : AbsoluteGaloisGroup K, σ • x = x ∨ σ • x = -x) → (2:ℕ) • x = 0

variable [DecidableEq K]

theorem elementary (h : NoLine W) : GroupType.elementary W.toAffine.Point := by
  rw [GroupType.elementary_iff]
  intro x hx
  apply W.basePointCoeff_injective
  rw [map_nsmul,map_zero]
  exact h _ (by rw [←map_nsmul,hx,map_zero]) (fun σ => .inl (W.smul_basePointCoeff σ x))

lemma split_iff_surj : Split W ↔ Function.Surjective (W.baseTorsionCoeff 2) := by
  constructor
  · intro h Q
    apply W.exists_baseTorsionCoeff_eq_of_forall_smul_eq
    intro σ
    apply Subtype.ext
    rw [coe_smul_torsionCoeff]
    exact h _ (AddSubgroup.torsionBy.nsmul_iff.mp Q.property) _
  · intro h x hx σ
    obtain ⟨P,t⟩ := h ⟨x,AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩
    have ht : W.basePointCoeff P = x := congrArg Subtype.val t
    rw [←ht,W.smul_basePointCoeff]

lemma card_base (n : ℕ) :
    Nat.card {x : W.toAffine.Point | n • x = 0} =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point n) :=
  Nat.card_congr
    ⟨fun x => ⟨x.1,AddSubgroup.torsionBy.nsmul_iff.mpr x.2⟩,
     fun x => ⟨x.1,AddSubgroup.torsionBy.nsmul_iff.mp x.2⟩,
     fun _ => rfl, fun _ => rfl⟩

theorem split_iff [CharZero K] [W.IsElliptic] :
    Split W ↔ Nat.card {x : W.toAffine.Point | (2:ℕ) • x = 0}=4 := by
  rw [split_iff_surj,card_base]
  have h : Nat.card (W.TorsionCoeff 2) = 4 := W.natCard_torsionCoeff (Tower.unit K 2)
  have e := Nat.bijective_iff_injective_and_card (W.baseTorsionCoeff 2)
  simpa only [Function.Bijective,h,W.baseTorsionCoeff_injective 2,true_and] using e

#print axioms elementary
#print axioms split_iff
end FourSelmer.Twist
