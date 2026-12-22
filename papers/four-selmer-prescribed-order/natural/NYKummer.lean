import NXClass
import TauCeti.FieldTheory.GaloisCohomology.Kummer

/-! Global and local quadratic characters as actual Kummer classes.
Localizations are defined by pullback in continuous Galois cohomology. -/
open TauCeti TauCeti.ContCohomology
noncomputable section
namespace FourSelmer.Character
variable (K : Type) [Field K] [CharZero K]

abbrev X (L : Type) [Field L] :=
  H1 (AbsoluteGaloisGroup L) (KummerCoeff L 2)

theorem two : IsUnit ((2:ℕ):K) := (Nat.cast_ne_zero.mpr (by decide : (2:ℕ) ≠ 0)).isUnit
def cls (a : Kˣ) : X K := (kummerMap K 2 (two K) a).toAdd

def integer {d : ℤ} (hd : d ≠ 0) : Kˣ := Units.mk0 (d:K) (Int.cast_ne_zero.mpr hd)
def ofInt {d : ℤ} (hd : d ≠ 0) := cls K (integer K hd)

lemma cls_eq (a b : Kˣ) : cls K a = cls K b ↔ IsSquare ((a:K)/b) := by
  unfold cls
  rw [Multiplicative.toAdd.injective.eq_iff,←div_eq_one,←map_div,
    kummerMap_eq_one_iff,← Units.val_div_eq_div_val,Units.isSquare_coe_iff,
    isSquare_iff_exists_sq]
  exact exists_congr fun _ => eq_comm

lemma same {x y : ℤ} (hx : x≠0) (hy : y≠0) :
    ofInt K hx = ofInt K hy ↔ IsSquare ((x:K)*y) := by
  have n : (y:K) ≠ 0 := Int.cast_ne_zero.mpr hy
  rw [ofInt,ofInt,cls_eq]
  change IsSquare ((x:K)/y) ↔ _
  rw [← Sieve.unit_mul n.isUnit ((x:K)/y),show (y:K)^2*(x/y)=x*y by field_simp]

def restrict (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :
    X ℚ →+ X K :=
  explicitMap1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
    (AbsoluteGaloisGroup K) (KummerCoeff K 2)
    (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange 2 τ)
    continuous_of_discreteTopology (kummerCoeffBaseChange_smul 2 τ)

theorem restrict_int (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    {d : ℤ} (hd : d ≠ 0) :
    restrict K τ (ofInt ℚ hd) = ofInt K hd := by
  refine (explicitMap1_kummerMap 2 τ (two ℚ) (integer ℚ hd)).trans ?_
  have e : Units.map (algebraMap ℚ K : ℚ →* K) (integer ℚ hd) = integer K hd := by
    apply Units.ext
    exact map_intCast (algebraMap ℚ K) d
  exact congrArg (cls K) e

def loc : X ℚ →+ X K := restrict K IsSepClosed.lift

@[simp] lemma loc_int {d : ℤ} (hd : d ≠ 0) :
    loc K (ofInt ℚ hd) = ofInt K hd := restrict_int K _ hd

abbrev Rep := {d : ℤ // Squarefree d}
def param (s : Rep) : X ℚ := ofInt ℚ s.property.ne_zero

theorem bijective : Function.Bijective param := by
  constructor
  · intro x y e
    have v : IsSquare ((x.val:ℚ)/y.val) := (cls_eq ℚ _ _).mp e
    have i := (Twist.part_eq_iff x.property.ne_zero y.property.ne_zero).mpr v
    rw [Twist.part_id x.property,Twist.part_id y.property] at i
    exact Subtype.ext i
  intro χ
  obtain ⟨q,hq⟩ := kummerMap_surjective (two ℚ) (Multiplicative.ofAdd χ)
  obtain ⟨d,⟨hd,z⟩,_⟩ := Twist.representative (q:ℚ) q.ne_zero
  have h : cls ℚ q = χ := congrArg Multiplicative.toAdd hq
  exact ⟨⟨d,hd⟩,((cls_eq ℚ q (integer ℚ hd.ne_zero)).mpr z).symm.trans h⟩

def equiv : Rep ≃ X ℚ := Equiv.ofBijective param bijective

theorem canonical {d : ℤ} (hd : d ≠ 0) :
    equiv ⟨Twist.part d,Twist.part_free d⟩ = ofInt ℚ hd := by
  symm
  apply (cls_eq ℚ _ _).mpr
  change IsSquare ((d:ℚ)/(Twist.part d:ℚ))
  rw [←Twist.part_eq_iff hd (Twist.part_ne d), Twist.part_id (Twist.part_free d)]

#print axioms bijective
#print axioms restrict_int
#print axioms canonical
end FourSelmer.Character
