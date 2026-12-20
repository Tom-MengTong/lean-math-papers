module

public import CasselsArithmetic.TwistSquare

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

variable {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic] (h : Good r D)
    {g : Closure} (hg : g^2 = 5)
    {K : Type} [Field K] [CharZero K] (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

include h hg τ in
theorem fixed_card (ns : ¬IsSquare (5:K)) :
    Nat.card (H0 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2)) = 2 := by
  let A := atTwo τ (Xcurve r D)
  let T := ((Xcurve r D)⁄K).twoTorsionCoeff marked_smooth marked_y
  have mt : T ∈ H0 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2) := by
    apply (FixedPoints.mem_addSubgroup _ _ _).mpr
    intro σ
    apply Subtype.ext
    rw [coe_smul_torsionCoeff]
    unfold T
    rw [coe_twoTorsionCoeff,smul_basePointCoeff]
  have a : (τ g)^2 = 5 := by rw [← map_pow,hg,map_ofNat]
  obtain ⟨σ,t⟩ := flip_exists a ns
  have moved {j : Closure} (hj : j^2 = 5) (m : σ (τ j) ≠ τ j) :
      σ • A (globalLabel h hj) ≠ A (globalLabel h hj) := by
    have step : σ • A (globalLabel h hj) = A (absoluteGaloisGroupMap τ σ • globalLabel h hj) :=
      ((Xcurve r D).torsionCoeffBaseChange_smul τ 2 σ _).symm
    rw [step,ne_eq,A.injective.eq_iff,label_stabilizer,← τ.injective.eq_iff]
    erw [absoluteGaloisGroupMap_commutes τ σ j]
    exact m
  have sum : A (globalLabel h hg + globalLabel h (opposite_label hg)) = T := by
    obtain ⟨x,q,v⟩ := mark_bc (r := r) (D := D) τ
    have eq : globalLabel h hg + globalLabel h (opposite_label hg) = x := by
      apply intoFour_inj
      rw [map_add,label_four h hg,label_four h (opposite_label hg),sum_marked h hg,q]
    rw [eq];exact v
  let H := H0 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2)
  have nt : (⟨T,mt⟩ : H) ≠ 0 := fun e =>
    twoTorsionCoeff_ne_zero _ _ _ (congrArg Subtype.val e)
  have dich (z : H) : z = 0 ∨ z = ⟨T,mt⟩ := by
    have f : σ • z.val = z.val := (FixedPoints.mem_addSubgroup _ _ _).mp z.property σ
    obtain ⟨x,hx⟩ := A.surjective z.val
    rw [← hx] at f
    rcases label_span h hg x with rfl|rfl|rfl|rfl
    · exact Or.inl (Subtype.ext (hx.symm.trans (map_zero _)))
    · exact (moved hg t f).elim
    · exact (moved (opposite_label hg) (by rw [map_neg,map_neg];simpa using t) f).elim
    exact Or.inr (Subtype.ext (hx.symm.trans sum))
  let j : Bool → H := fun b => if b then ⟨T,mt⟩ else 0
  have bij : Function.Bijective j := by
    constructor
    · intro x y
      cases x <;> cases y <;> simp [j,nt,Ne.symm nt]
    intro x
    rcases dich x with e|e
    · exact ⟨false,e.symm⟩
    exact ⟨true,e.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective j bij)).symm.trans (by simp)

end Twist
end
end CasselsRelations.Arith
