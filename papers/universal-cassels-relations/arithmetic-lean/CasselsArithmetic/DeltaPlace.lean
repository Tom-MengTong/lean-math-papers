module

public import CasselsArithmetic.DeltaMark
public import CasselsArithmetic.Transport

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] [CharZero K] {X Y : WeierstrassCurve ℚ}
    [X.IsElliptic] [Y.IsElliptic] (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

def atFour (X : WeierstrassCurve ℚ) [X.IsElliptic] :
    X.TorsionCoeff 4 ≃+ (X⁄K).TorsionCoeff 4 := by
  have h : IsUnit ((4:ℕ) : K) := by norm_num
  have r : IsUnit ((4:ℕ) : ℚ) := by norm_num
  let _ : Finite (X.TorsionCoeff 4) := Nat.finite_of_card_ne_zero (by
    rw [X.natCard_torsionCoeff r]; decide)
  let _ : Finite ((X⁄K).TorsionCoeff 4) := Nat.finite_of_card_ne_zero (by
    rw [(X⁄K).natCard_torsionCoeff h]; decide)
  refine AddEquiv.ofBijective (X.torsionCoeffBaseChange τ 4)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_,by
      rw [X.natCard_torsionCoeff r,(X⁄K).natCard_torsionCoeff h]⟩)
  intro x y e
  rw [← sub_eq_zero] at e ⊢
  rw [← map_sub] at e
  apply Subtype.ext
  apply (base_zero (W := X) τ _).mp
  rw [← X.coe_torsionCoeffBaseChange τ 4 (x-y),e,ZeroMemClass.coe_zero]

variable (m : Mark X Y)

def localize : Mark (X⁄K) (Y⁄K) where
  f := (atFour τ X).symm.trans (m.f.trans (atFour τ Y))
  act σ z := by
    obtain ⟨x,rfl⟩ := (atFour τ X).surjective z
    have e : σ • atFour τ X x = atFour τ X (absoluteGaloisGroupMap τ σ • x) :=
      (X.torsionCoeffBaseChange_smul τ 4 σ x).symm
    simp only [AddEquiv.trans_apply,e,AddEquiv.symm_apply_apply,m.act]
    exact Y.torsionCoeffBaseChange_smul τ 4 σ _

theorem local_four (x : X.TorsionCoeff 4) :
    (localize τ m).f (X.torsionCoeffBaseChange τ 4 x) = Y.torsionCoeffBaseChange τ 4 (m.f x) :=
  congrArg (fun y => atFour τ Y (m.f y)) ((atFour τ X).symm_apply_apply x)

omit [X.IsElliptic] in
theorem up_base (x : X.TorsionCoeff 2) :
    up (X⁄K) (X.torsionCoeffBaseChange τ 2 x) = X.torsionCoeffBaseChange τ 4 (up X x) := by
  apply Subtype.ext
  change (X.torsionCoeffBaseChange τ 2 x).val = _
  exact (X.coe_torsionCoeffBaseChange τ 2 x).trans (X.coe_torsionCoeffBaseChange τ 4 (up X x)).symm

theorem local_two :
    (localize τ m).two = atMap τ m.two := by
  ext1 z
  obtain ⟨x,rfl⟩ := (atTwo τ X).surjective z
  change (localize τ m).two (X.torsionCoeffBaseChange τ 2 x) = atMap τ m.two (X.torsionCoeffBaseChange τ 2 x)
  rw [atMap_base]
  apply inj _
  rw [Mark.on_two,up_base,local_four,up_base,Mark.on_two]

variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]

def rows (h : Good r D) (k : Good s D) (hg : g^2 = 5) : Mark (Xcurve r D) (Xcurve s D) :=
  ⟨matchFour h k hg,match_action h k hg⟩

theorem rows_two (h : Good r D) (k : Good s D) (hg : g^2 = 5) :
    (localize τ (rows h k hg)).two = atMap τ (matchTwo h k hg) := by
  rw [local_two]
  rfl

end Delta
end
end CasselsRelations.Arith
