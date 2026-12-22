import ZUPlane
import CasselsArithmetic.ResTwo
import CasselsArithmetic.QuartaBase

/-! Restriction of prescribed cochains along an arbitrary embedding of
separable closures. No choice of the sign of the local square root is
made independently of the global lift. -/
noncomputable section
open TauCeti ContCohomology WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith
open Classical
namespace FourSelmer.Bridge
open Mixed Delta
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve ℚ}
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "C" => SeparableClosure ℚ
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K
local notation "Y" => (X⁄K)
variable {s a b n : SeparableClosure ℚ} {A : CharBit ℚ}

def restrict (A : CharBit ℚ) : CharBit K where
  bit g := A.bit (absoluteGaloisGroupMap ι g)
  cont := A.cont.comp (absoluteGaloisGroupMap ι).continuous
  add g h := by rw [map_mul,A.add]

theorem res_eps (i : Bit) : ι (eps i) = eps i := by
  unfold eps;split <;> simp

theorem Controlled.res (m : Controlled A s) : Controlled (restrict ι A) (ι s) := by
  refine ⟨(map_ne_zero_iff _ ι.injective).mpr m.nz,fun g => ?_⟩
  erw [← absoluteGaloisGroupMap_commutes ι g s,m.act,map_mul,res_eps]
  rfl

theorem Sees.res {g : G} {i : Bit} (v : Sees (K:=ℚ) (absoluteGaloisGroupMap ι g) s i) :
    Sees (K:=K) g (ι s) i := by
  obtain ⟨z,t,e⟩ := v
  exact ⟨ι z,by rw [←map_pow,t],by erw [←absoluteGaloisGroupMap_commutes ι g z,e,map_mul,res_eps];rfl⟩

theorem NormDatum.res (N : NormDatum s n a b) : NormDatum (ι s) (ι n) (ι a) (ι b) where
  first g := by erw [←absoluteGaloisGroupMap_commutes ι g a,N.first];rfl
  second g := by erw [←absoluteGaloisGroupMap_commutes ι g b,N.second];rfl
  norm := by rw [←map_pow,←map_pow,←map_pow,←map_mul,←map_sub,N.norm]

theorem res_gamma (s a b n : C) : ι (gamma s a b n) = gamma (ι s) (ι a) (ι b) (ι n) := by
  simp [gamma,map_ofNat]

variable {U : X.TorsionCoeff 2} {x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}

theorem res_source (p : ∀ g, x.val g = select U (A.bit g)) (g : G) :
    (localRep ι x).val g =
      select (X.torsionCoeffBaseChange ι 2 U) ((restrict ι A).bit g) := by
  let y := absoluteGaloisGroupMap ι g
  change X.torsionCoeffBaseChange ι 2 (x.val y) = select _ (A.bit y)
  rw [p,select,select]
  split
  · exact map_zero _
  rfl

set_option maxHeartbeats 900000
theorem Face.res (u : Face U s) (h : ((Y)⁄L).toAffine.Nonsingular (ι s) 0)
    (d : ((Y)⁄L).toAffine.polynomialY.evalEval (ι s) 0 = 0) :
    Face (X.torsionCoeffBaseChange ι 2 U) (ι s) := by
  refine ⟨h,d,?_,fun g => by erw [←absoluteGaloisGroupMap_commutes ι g s,u.fixed];rfl⟩
  erw [coe_torsionCoeffBaseChange,u.coord]
  erw [pointCoeffBaseChange_pointCoeffEquiv_some]
  apply congrArg (Y).pointCoeffEquiv
  erw [Point.some.injEq]
  exact ⟨rfl,map_zero _⟩

variable [X.IsElliptic] {z : Lift x} {p : U ≠ 0}

theorem Reads.res (u : Reads z A p s) (q : X.torsionCoeffBaseChange ι 2 U ≠ 0) :
    Reads (Quarta.loc ι z) (restrict ι A) q (ι s) := by
  intro g h
  obtain ⟨r,l,t⟩ := u (absoluteGaloisGroupMap ι g) h
  refine ⟨X.torsionCoeffBaseChange ι 2 r,?_,?_⟩
  · rw [up_base,l]
    rfl
  have k : test q (X.torsionCoeffBaseChange ι 2 r) = test p r := by
    rw [test_eval,test_eval]
    exact chip_inj (atTwo ι X).toAddMonoidHom (atTwo ι X).injective U r
  rw [k]
  exact t.res ι

#print axioms res_source
#print axioms Reads.res
end FourSelmer.Bridge
