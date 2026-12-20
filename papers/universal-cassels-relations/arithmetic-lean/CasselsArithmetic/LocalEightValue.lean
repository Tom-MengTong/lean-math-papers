module

public import CasselsArithmetic.LocalEightUnramified
public import CasselsArithmetic.DeltaBatch
public import CasselsArithmetic.DeltaSymbol

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace LocalEight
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

variable {K : Type} [Field K] [CharZero K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "A" => Xcurve r D
local notation "X" => ((Xcurve r D)⁄K)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2
local notation "H" => AbsoluteGaloisGroup K
local notation "Z" => Z1 (AbsoluteGaloisGroup K) (WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄K) 2)
local notation "f" => localize τ (rows h h hg)
local notation "B" => sumGap h hg w M L

def Known (x y : Z) (c : I → Br K) : Prop :=
  point f y ∧ ∀ i, point (localize τ (rows h (w i) hg)) y ∧
    Value f (localize τ (rows h (w i) hg)) x y (c i)

set_option synthInstance.maxHeartbeats 150000 in
theorem sum_value (y : Z) (d : I → Z) :
    (X).torsionWeilBrauerPairing 2 (two_unit K)
      (H1pi _ _ (∑ i, d i)) (H1pi _ _ y) =
    ∑ i, (X).torsionWeilBrauerPairing 2 (two_unit K)
      (H1pi _ _ (d i)) (H1pi _ _ y) := by
  rw [map_sum,map_sum,AddMonoidHom.finsetSum_apply]

omit [(Xcurve r D).IsElliptic] in
theorem sum_val (d : I → Z) (σ : H) : (∑ i, d i).val σ = ∑ i, (d i).val σ := by
  suffices v : ∀ S : Finset I, (∑ i ∈ S, d i).val σ = ∑ i ∈ S, (d i).val σ from v _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert i S e t =>
    rw [Finset.sum_insert e,Finset.sum_insert e,← t]
    rfl

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
include M L in
theorem value (s : H) (neg : ∀ z : (X).TorsionCoeff 4, s • z = -z)
    (index : (nsmulAddMonoidHom (α := (X).toAffine.Point) 2).range.index =
      Nat.card (AddSubgroup.torsionBy (X).toAffine.Point 2))
    {x y : Z} {c : I → Br K} (known : Known h hg w τ x y c)
    (hx : H1pi _ _ x ∈ ((X).kummerMap 2 (two_unit K)).range)
    {z : U} (zs : x.val s = π z) :
    ∃ d : Z, (∀ σ : H, d.val σ = π (B (absoluteGaloisGroupMap τ σ) z)) ∧
      ∑ i, c i = (X).torsionWeilBrauerPairing 2 (two_unit K)
        (H1pi _ _ d) (H1pi _ _ y) := by
  choose a b u v t using fun i => evaluate (localized τ M) (localized τ (L i)) s neg index x hx
  refine ⟨∑ i, diff (a i) (b i),fun σ => ?_,?_⟩
  · rw [sum_val,sumGap,AddMonoidHom.finsetSum_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [t,zs,defect_base]
  rw [sum_value]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a',b',l,m,q⟩ := (known.2 i).2
  exact q.symm.trans (independent l m (u i) (v i) known.1 (known.2 i).1)

end LocalEight
end
end CasselsRelations.Arith
