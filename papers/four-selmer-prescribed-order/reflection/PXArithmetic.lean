import PXRoot
import PXAlgebra

/-! The actual local subgroup and the identity that forces the
alternating trace form in the linear algebra argument. -/
noncomputable section
open TauCeti ContCohomology CasselsRelations.Arith WeierstrassCurve WeierstrassCurve.Affine
open FourSelmer.Flip
namespace FourSelmer.Signed
open Patch
variable {K : Type} [Field K] [CharZero K] [DecidableEq K] {X : WeierstrassCurve K}
  [X.IsElliptic] {e a b : K} (r : Roots X e a b)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 36000

def localImage (D : Flat X) : Submodule F (ScalarH K × ScalarH K) :=
  AddSubgroup.toZModSubmodule 2
    (D.read.toAddMonoidHom.comp (X.kummerMap 2 (two_unit K))).range

def Aligned (D : Flat X) (r : Roots X e a b) : Prop :=
  D.a = r.line ∧ D.b = r.swap.line

theorem Aligned.read {D : Flat X} {r : Roots X e a b} (t : Aligned D r)
    (P : X.toAffine.Point) :
    D.read (X.kummerMap 2 (two_unit K) P) =
      (value (r.coord P),value (r.swap.coord P)) := by
  apply Prod.ext
  · change D.extract D.a _ = _
    rw [t.1]
    exact r.kummer D P
  · change D.extract D.b _ = _
    rw [t.2]
    exact r.swap.kummer D P

theorem Aligned.mem {D : Flat X} {r : Roots X e a b} (t : Aligned D r)
    {z : ScalarH K × ScalarH K} :
    z ∈ localImage D ↔ ∃ P : X.toAffine.Point, (value (r.coord P),
      value (r.swap.coord P)) = z := by
  change (∃ P, D.read (X.kummerMap 2 (two_unit K) P) = z) ↔ _
  simp only [t.read]

theorem Aligned.fst {D : Flat X} {r : Roots X e a b} (t : Aligned D r)
    {x : ScalarH K} :
    x ∈ image (U:=ScalarH K) (localImage D) ↔ ∃ P : X.toAffine.Point, value (r.coord P) = x := by
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨P,rfl⟩ := t.mem.mp h
    exact ⟨P,rfl⟩
  rintro ⟨P,rfl⟩
  exact ⟨_,t.mem.mpr ⟨P,rfl⟩,rfl⟩

theorem Aligned.snd {D : Flat X} {r : Roots X e a b} (t : Aligned D r)
    {x : ScalarH K} :
    x ∈ proj (U:=ScalarH K) (localImage D) ↔ ∃ P : X.toAffine.Point, value (r.swap.coord P) = x := by
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨P,rfl⟩ := t.mem.mp h
    exact ⟨P,rfl⟩
  rintro ⟨P,rfl⟩
  exact ⟨_,t.mem.mpr ⟨P,rfl⟩,rfl⟩

theorem Roots.conic (c : Kˣ) (h : (c:K) = b-a) (P : X.toAffine.Point) :
    hilbertSymbol (r.coord P) (r.swap.coord P*c) = 1 := by
  rcases P with _|⟨x,y,p⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def,r.coord_zero]
    exact hilbertSymbol_eq_one_of_isSquare_left ⟨1,by simp⟩ _
  refine norm_identity a b (x-e) y ((r.eqn x y).mp p.1) _ _ c ?_ ?_ h
  · rw [r.coord_at, sub_eq_zero]
    by_cases t : x = e <;> simp [t]
  rw [r.swap.coord_at, sub_eq_iff_eq_add', ← sub_sub]
  split <;> ring

theorem Aligned.quadratic {D : Flat X} {r : Roots X e a b} (t : Aligned D r)
    (add : ∀ s f g : ScalarH K, pairBit (s+f) g = pairBit s g + pairBit f g)
    (c : Kˣ) (h : (c:K) = b-a)
    (z : ScalarH K × ScalarH K) (m : z ∈ localImage D) :
    pairBit z.1 z.2 = pairBit z.1 (value c) := by
  obtain ⟨P,rfl⟩ := t.mem.mp m
  exact read_norm add _ _ c (r.conic c h P)

#print axioms Aligned.quadratic
end FourSelmer.Signed
