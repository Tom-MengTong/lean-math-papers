module

public import CasselsArithmetic.BitHasseCocycle

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BitHasse
open Primes CasselsRelations.Frame ResiduePair
variable {K : Type} [Field K] [CharZero K]
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => KummerCoeff K 2
local notation "Z" => Z2 G U

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

local notation "H" => Z1 G U
def label (x : H) (g : G) : F := code K (x.val g)
theorem label_cont (x : H) : Continuous (label x) :=
  (continuous_of_discreteTopology (f:=code K)).comp (mem_Z1_iff.mp x.property).1

theorem label_mul (x : H) (g h : G) : label x (g*h) = label x g + label x h := by
  rw [label,(mem_Z1_iff.mp x.property).2,fixed_mu,map_add,add_comm]
  rfl

theorem label_zero (x : H) (g : G) : label x g = 0 ↔ x.val g = 0 :=
  AddEquiv.map_eq_zero_iff _

theorem pairing (h : IsPrimitiveRoot (-1:K) 2) (x y : U) :
    kummerCoeffPairing (kummerCupPairing (-1) h) x y =
      (code K).symm (code K x * code K y) := by
  by_cases z : x = 0
  · simp [z]
  have n : ((x.toMul : (SeparableClosure K)ˣ):SeparableClosure K) ≠ 1 := by
    intro e
    exact z (Additive.toMul.injective (Subtype.ext (Units.ext e)))
  have v : ((x.toMul : (SeparableClosure K)ˣ):SeparableClosure K)^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val,show (x.toMul : (SeparableClosure K)ˣ)^2 = 1 from
      x.toMul.property,Units.val_one]
  have e : ((x.toMul : (SeparableClosure K)ˣ):SeparableClosure K) =
      algebraMap K (SeparableClosure K) (-1) ^ (1:ℤ) := by
    rw [zpow_one,map_neg,map_one]
    exact (sq_eq_one_iff.mp v).resolve_left n
  rw [kummerCoeffPairing_kummerCupPairing_of_eq_pow _ _ e,one_zsmul,
    (binary _).resolve_left (mt (AddEquiv.map_eq_zero_iff _).mp z),one_mul,AddEquiv.symm_apply_apply]

def cupChain (x y : H) : Chain K := fun p => label x p.1 * label y p.2
theorem closed_cup (x y : H) : Closed (cupChain x y) := by
  refine ⟨((label_cont x).comp continuous_fst).mul ((label_cont y).comp continuous_snd),?_⟩
  intro g h j
  simp only [cupChain,label_mul,add_mul,mul_add]
  abel

theorem image_cup (x y : H) {a b : Kˣ} (p : H1pi _ _ x = value a) (q : H1pi _ _ y = value b) :
    image (closed_cup x y) = kummerBrauerClass (-1) (.neg_one 0 (by decide)) a b := by
  rw [image,kummerBrauerClass_def,kummerClass_eq_muNRepH1Equiv_kummerMap,
    kummerClass_eq_muNRepH1Equiv_kummerMap,cup_muNRepH1Equiv]
  unfold value at p q
  rw [← p,← q]
  simp only [QuotientAddGroup.mk'_apply,explicitCup11_mk]
  congr 3
  apply Subtype.ext
  funext ⟨g,h⟩
  change (code K).symm (code K (x.val g) * code K (y.val h)) =
    kummerCoeffPairing (kummerCupPairing (-1) _) (x.val g) (g • y.val h)
  rw [fixed_mu,pairing]

end BitHasse
end
end CasselsRelations.Arith
