module

public import CasselsArithmetic.SmallPlacePlane
public import CasselsArithmetic.BlockAnchored

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace GlobalTag
open Primes CasselsRelations.Frame
open Mixed ResiduePair
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "X" => Xcurve r D
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "Z" => Z1 G U
local notation "T₀" => T r D
local notation "P₀" => globalLabel h hg
local notation "x₁" => test (Pnz h hg)
local notation "x₂" => test (Tnz r D)
local notation "base" => H1 G U
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000


theorem same {A : Type} [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul G A]
    {x y : Z1 G A} (e : H1pi _ _ x = H1pi _ _ y) {σ : G}
    (q : ∀ z : A, σ • z = z) : x.val σ = y.val σ := by
  have t : H1pi _ _ (x-y) = 0 := sub_eq_zero.mpr e
  rw [QuotientAddGroup.mk'_apply,H1pi_eq_zero_iff,mem_B1_iff] at t
  obtain ⟨P,k⟩ := t
  have u := k σ
  rw [q,sub_self] at u
  exact sub_eq_zero.mp u.symm

theorem reads {a : ℚˣ} {x : Z1 G (KummerCoeff ℚ 2)} (e : H1pi _ _ x = value a)
    (σ : G) : Mixed.Reads σ ((a:ℚ):Closure) (val₂ ℚ (x.val σ)) := by
  obtain ⟨u,r₀⟩ := IsAlgClosed.exists_pow_nat_eq ((a:ℚ):Closure) (by decide : 0 < 2)
  have n : u ≠ 0 := fun h => (show ((a:ℚ):Closure) ≠ 0 by exact_mod_cast a.ne_zero)
    (by rw [← r₀,h];simp)
  let y := Units.mk0 u n
  have f : y^2 = Units.map (algebraMap ℚ Closure).toMonoidHom a :=
    Units.ext (by rw [Units.val_pow_eq_pow_val]; exact r₀)
  let z : Z1 G (KummerCoeff ℚ 2) :=
    ⟨TauCeti.kummerCocycle f, TauCeti.kummerCocycle_mem_Z1 f⟩
  have eq : H1pi _ _ x = H1pi _ _ z := by
    rw [e,value,kummerMap_eq_kummerCocycleClass _ f,kummerCocycleClass_def]
  have b : val₂ ℚ (x.val σ) = 0 ↔ σ u = u := by
    rw [val₂_zero,same eq (σ := σ) (fun v =>
      two_ext (natCard_kummerCoeff (two_unit ℚ)) (smul_eq_zero_iff_eq _))]
    change TauCeti.kummerCocycle f σ = 0 ↔ _
    rw [TauCeti.kummerCocycle_eq_zero_iff,Units.ext_iff,AlgEquiv.smul_units_def,
      Units.coe_map,MonoidHom.coe_ofClass]
    rfl
  refine ⟨u,r₀,?_⟩
  by_cases l : val₂ ℚ (x.val σ) = 0
  · simp [l,b.mp l]
  have q : (σ u)^2 = u^2 := by rw [← map_pow,r₀,map_ratCast]
  simp [Mixed.sign,l,(sq_eq_sq_iff_eq_or_eq_neg.mp q).resolve_left (mt b.mpr l)]

omit [(Xcurve r D).IsElliptic] in
theorem cohom_read {A : Type} [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul G A]
    [DiscreteTopology A] (f : A →+[G] KummerCoeff ℚ 2) {x : Z1 G A} {u : ℚˣ}
    (e : explicitCoeff1 _ _ f continuous_of_discreteTopology (H1pi _ _ x) = value u)
    (σ : G) : Mixed.Reads σ ((u:ℚ):Closure) (val₂ ℚ (f (x.val σ))) := by
  rw [QuotientAddGroup.mk'_apply,explicitCoeff1_mk] at e
  have t := reads e σ
  erw [cocyclesMap1_apply] at t
  exact t

end GlobalTag
end
end CasselsRelations.Arith
