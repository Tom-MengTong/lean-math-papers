module

public import CasselsArithmetic.LocalEightInert
public import CasselsArithmetic.TwistMark

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace SmallPlace
open Mixed
open Primes CasselsRelations.Frame
variable {r : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

open Delta
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "V" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 8

variable {I : Type} [Fintype I] {b : I → Row} [∀ i, (Xcurve (b i) D).IsElliptic]
    (w : ∀ i, Good (b i) D) (M : Eight (rows h h hg)) (L : ∀ i, Eight (rows h (w i) hg))
    (ev : Even (Fintype.card I)) {a : ℤ} (j : (∏ i, (b i).N) = a^2)

local notation "B" => sumGap h hg w M L
local notation "P" => globalLabel h hg
local notation "T₀" => T r D

variable {K : Type} [Field K] [CharZero K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "A" => Xcurve r D
local notation "X" => ((Xcurve r D)⁄K)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2
local notation "H" => AbsoluteGaloisGroup K
local notation "Z" => Z1 (AbsoluteGaloisGroup K) (WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄K) 2)

open LocalEight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

theorem base_mark : ∃ z : AddSubgroup.torsionBy (X).toAffine.Point 2,
    (X).baseTorsionCoeff 2 z = π T₀ ∧
    (X).kummerMap 2 (two_unit K) z.val = Twist.mark r D K := by
  obtain ⟨v,hv,a⟩ := mark_bc (r := r) (D := D) τ
  have l : v = T₀ := intoFour_inj _ (hv.trans (origin_into r D).symm)
  rw [l] at a
  obtain ⟨z,e⟩ := (X).exists_baseTorsionCoeff_eq_of_forall_smul_eq (m := 2)
    (Q := π T₀) (fun σ => ((A).torsionCoeffBaseChange_smul τ 2 σ T₀).symm.trans
      (congrArg π (actionT _)))
  refine ⟨z,e,congrArg ((X).kummerMap 2 (two_unit K)) ?_⟩
  apply (X).basePointCoeff_injective
  rw [← coe_baseTorsionCoeff,e,a,coe_twoTorsionCoeff]
  rfl

include M L in
theorem marked_value {x y : Z} {c : I → Br K} (known : Known h hg w τ x y c)
    (hx : H1pi _ _ x = Twist.mark r D K) :
    ∃ d : Z, (∀ σ : H, d.val σ = π (B (absoluteGaloisGroupMap τ σ) T₀)) ∧
      ∑ i, c i = (X).torsionWeilBrauerPairing 2 (two_unit K)
        (H1pi _ _ d) (H1pi _ _ y) := by
  obtain ⟨z,k,m⟩ := base_mark (r := r) (D := D) τ
  have j (i : I) : ∃ d : Z,
      (∀ σ : H, d.val σ = defect (localized τ M) (localized τ (L i)) σ (π T₀)) ∧
      c i = (X).torsionWeilBrauerPairing 2 (two_unit K) (H1pi _ _ d) (H1pi _ _ y) := by
    obtain ⟨Q,u,l,v,s,r₀,t,a,d⟩ := lift_defect (localized τ M) (localized τ (L i))
      ((X).baseTorsionCoeff 2 z) (fun σ => (X).smul_baseTorsionCoeff σ z)
    have eq := hx.trans ((project_class z s r₀).trans m).symm
    obtain ⟨l',v',j',a',i'⟩ := (known.2 i).2.congr eq rfl
    exact ⟨diff l v, by rw [← k];exact d,
      i'.symm.trans (independent j' a' t a known.1 (known.2 i).1)⟩
  choose d e f using j
  refine ⟨∑ i, d i,fun σ => ?_,?_⟩
  · rw [sum_val,sumGap,AddMonoidHom.finsetSum_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [e,defect_base]
  rw [sum_value]
  exact Finset.sum_congr rfl fun i _ => f i

end SmallPlace
end
end CasselsRelations.Arith
