module

public import CasselsArithmetic.GlobalTagPrimary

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


variable {τ : Places}
theorem toTwo_read {m : ℕ} (e : m = 2)
    (x : (Xcurve r D).selmerGroup (L := Loc) τ m) :
    tests (markedTest r D) (Delta.toTwo τ e x).val =
    explicitCoeff1 _ _ (reindex (W := Xcurve r D) e (markedTest r D))
      continuous_of_discreteTopology x.val := by
  subst m
  rfl

theorem toTwo_rep {m : ℕ} (e : m = 2) (x : (Xcurve r D).selmerGroup (L := Loc) τ m)
    {z : G → (X).PointCoeff} (f : MS.Presents X τ x z) :
    MS.Presents X τ (Delta.toTwo τ e x) z := by subst m; exact f

variable {Y : WeierstrassCurve ℚ} [Y.IsElliptic]
    (ψ : Isogeny Y.toAffine (Xcurve r D).toAffine) (d : ψ.degree = 2)
    {η : (ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}
    (i : Function.Bijective η)
local notation "j" => ψ.dual.selmerGroupToTorsion (L := Loc) τ
local notation "deg" => ψ.degree_dual.trans d

include h i in
theorem signed (x : ψ.dual.selmerGroup (L := Loc) τ)
    {u : ℚˣ} {a : ℤ} (p : (u:ℚ) = a) (e : explicitCoeff1 _ _ η continuous_of_discreteTopology x.val = value u) :
    Secondary (Delta.toTwo τ deg (j x)).val a := by
  obtain ⟨c,t⟩ := QuotientAddGroup.mk'_surjective _ x.val
  obtain ⟨ξ,s,f⟩ := toTwo_rep deg (j x) (MS.on_right ψ τ x c t)
  change ∀ σ, (ξ.val σ).val = (c.val σ).val at f
  have l := cohom_read η ((congrArg (explicitCoeff1 _ _ η continuous_of_discreteTopology) t).trans e)
  refine ⟨ξ,s,fun σ => ⟨?_,?_⟩⟩
  · have y := (geometric_kernel (originX r D) ψ.dual deg (kills_mark ψ.dual deg h.only_two.2)
        (ψ.dual.kerCoeffToTorsionCoeff (c.val σ))).mp (by
      apply Subtype.ext
      rw [Isogeny.coe_torsionCoeffToDualKerCoeff,ψ.dual.coe_kerCoeffToTorsionCoeff]
      exact (c.val σ).property)
    rw [ψ.dual.coe_kerCoeffToTorsionCoeff,← f] at y
    exact y.imp (fun b => Subtype.ext b)
      (fun b => Subtype.ext (b.trans (coe_twoTorsionCoeff _ _ _).symm))
  have m : val₂ ℚ (η (c.val σ)) = if ξ.val σ = 0 then 0 else 1 := by
    apply two_ext (by rw [Nat.card_eq_fintype_card,ZMod.card])
    rw [val₂_zero,← map_zero η,i.injective.eq_iff]
    have eq : c.val σ = 0 ↔ ξ.val σ = 0 := by
      rw [← Subtype.val_inj (a := c.val σ) (b := 0),← Subtype.val_inj (a := ξ.val σ) (b := 0),f]
      rfl
    simp [eq]
  simpa only [p,Rat.cast_intCast,m] using l σ

end GlobalTag
end
end CasselsRelations.Arith
