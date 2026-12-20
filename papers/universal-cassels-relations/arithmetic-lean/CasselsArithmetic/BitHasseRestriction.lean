module

public import CasselsArithmetic.BitHasseCocycle
public import CasselsArithmetic.HasseLift

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BitHasse
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000
open Primes CasselsRelations.Frame ResiduePair
variable {K : Type} [Field K] [CharZero K]
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => KummerCoeff K 2
local notation "Z" => Z2 G U

variable {k : Type} [Field k] [CharZero k] [Algebra k K]
  (ι : SeparableClosure k →ₐ[k] SeparableClosure K)

theorem image_res {a : Chain k} (e : Closed a) :
    brBaseChange k K (image e) = image (closed_res ι e) := by
  unfold image
  rw [brBaseChange_h2MuToBr_muNRepH2Equiv 2 ι,QuotientAddGroup.mk'_apply,
    explicitMap2_mk]
  congr 3
  apply Subtype.ext
  funext ⟨g,h⟩
  erw [cocyclesMap2_apply]
  apply (code K).injective
  rw [code_base]
  simp only [cocycle,res,AddEquiv.apply_symm_apply]

theorem hasse {c : Chain ℚ} (a : Closed c) (τ : Places)
    (r : ∀ v, Exact (res (τ v) c)) : Exact c := by
  apply (image_zero a).mp
  apply brLocalization_injective ℚ
  rw [map_zero]
  apply localization_zero
  intro v
  rw [image_res (τ v)]
  exact (image_zero _).mpr (r v)

theorem exact_sub {a b : Chain K} (e : Closed a) (f : Closed b)
    (h : image e = image f) : Exact (fun p => a p - b p) := by
  have g : Closed (fun p => a p - b p) := by
    refine ⟨e.1.sub f.1,fun s t u => ?_⟩
    rw [sub_add_sub_comm,e.2,f.2,sub_add_sub_comm]
  apply (image_zero g).mp
  have t : cocycle g = cocycle e - cocycle f := by
    apply Subtype.ext
    funext t
    exact map_sub (code K).symm _ _
  unfold image
  rw [t,map_sub (H2pi G U),map_sub,map_sub]
  exact sub_eq_zero.mpr h

end BitHasse
end
end CasselsRelations.Arith
