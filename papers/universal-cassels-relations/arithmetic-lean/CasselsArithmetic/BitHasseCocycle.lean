module

public import CasselsArithmetic.ResiduePairBit
public import CasselsArithmetic.BoundaryBrauer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BitHasse
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1000000
open Primes CasselsRelations.Frame ResiduePair
variable {K : Type} [Field K] [CharZero K]
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => KummerCoeff K 2
local notation "Z" => Z2 G U

def code (K : Type) [Field K] [CharZero K] : KummerCoeff K 2 ≃+ F :=
  AddEquiv.ofBijective (val₂ K) ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨val₂_inj, (natCard_kummerCoeff (two_unit K)).trans (by
      rw [Nat.card_eq_fintype_card,ZMod.card])⟩)

theorem fixed_mu (s : G) (x : U) : s • x = x :=
  two_ext (natCard_kummerCoeff (two_unit K)) (smul_eq_zero_iff_eq _)

variable {k : Type} [Field k] [CharZero k] [Algebra k K]
  (ι : SeparableClosure k →ₐ[k] SeparableClosure K)

theorem code_base (x : KummerCoeff k 2) :
    code K (kummerCoeffBaseChange 2 ι x) = code k x := by
  apply two_ext (by rw [Nat.card_eq_fintype_card,ZMod.card])
  rw [AddEquiv.map_eq_zero_iff,AddEquiv.map_eq_zero_iff,map_eq_zero_iff _ (roots_inj ι)]

def Chain (K : Type) [Field K] := AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → F

def Closed (c : Chain K) : Prop :=
  Continuous c ∧ ∀ g h i, c (g*h,i) + c (g,h) = c (h,i) + c (g,h*i)

def Exact (c : Chain K) : Prop :=
  ∃ b : AbsoluteGaloisGroup K → F, Continuous b ∧ ∀ g h, b h - b (g*h) + b g = c (g,h)

def res (ι : SeparableClosure k →ₐ[k] SeparableClosure K) (c : Chain k) : Chain K :=
  fun p => c (absoluteGaloisGroupMap ι p.1,absoluteGaloisGroupMap ι p.2)

omit [CharZero k] [CharZero K] in
theorem closed_res {c : Chain k} (a : Closed c) : Closed (res ι c) := by
  refine ⟨a.1.comp (((absoluteGaloisGroupMap ι).continuous.comp continuous_fst).prodMk
    ((absoluteGaloisGroupMap ι).continuous.comp continuous_snd)),?_⟩
  intro g h i
  simp only [res,map_mul,a.2]

def cocycle {c : Chain K} (a : Closed c) : Z :=
  ⟨fun p => (code K).symm (c p),mem_Z2_iff.mpr
    ⟨(continuous_of_discreteTopology (f:=(code K).symm)).comp a.1,by
      intro g h i
      dsimp only
      rw [fixed_mu,← map_add,← map_add,a.2]⟩⟩

def image {c : Chain K} (a : Closed c) : Br K :=
  h2MuToBr 2 K (muNRepH2Equiv 2 K (H2pi _ _ (cocycle a)))

theorem image_two {c : Chain K} (a : Closed c) : (2:ℕ) • image a = 0 := by
  have e : (2:ℕ) • cocycle a = 0 := by
    rw [two_smul]
    apply Subtype.ext
    funext p
    exact twice_zero (natCard_kummerCoeff (two_unit K)) _
  have u := map_nsmul (H2pi G U) 2 (cocycle a)
  rw [e,map_zero] at u
  rw [image,← map_nsmul,← map_nsmul,← u,map_zero,map_zero]

theorem image_zero {c : Chain K} (a : Closed c) : image a = 0 ↔ Exact c := by
  rw [image,map_eq_zero_iff _ (h2MuToBr_injective 2 K (two_unit K)),AddEquiv.map_eq_zero_iff,
      QuotientAddGroup.mk'_apply,H2pi_eq_zero_iff,mem_B2_iff']
  constructor
  · rintro ⟨b,r,t⟩
    refine ⟨_,(continuous_of_discreteTopology (f:=code K)).comp r,fun g h => ?_⟩
    have e := congrArg (code K) (t g h)
    simpa only [Function.comp_apply,fixed_mu,map_sub,map_add,cocycle,AddEquiv.apply_symm_apply] using e
  · rintro ⟨b,r,t⟩
    refine ⟨_,(continuous_of_discreteTopology (f:=(code K).symm)).comp r,fun g h => ?_⟩
    simp only [Function.comp_apply,fixed_mu,cocycle,← map_sub,← map_add,t]

end BitHasse
end
end CasselsRelations.Arith
