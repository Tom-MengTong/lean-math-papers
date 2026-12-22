import ZYMarked
import ZXGlobal
import ZSTransport

/-! Direct comparison on the actual Selmer groups in the paper.
The rational unit may be represented by any of its polynomials. -/
noncomputable section
open WeierstrassCurve TauCeti ContCohomology CasselsRelations.Arith
namespace FourSelmer.Bridge
open FourSelmer.Pick FourSelmer.Place FourSelmer.Replace
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] [X.IsCharNeTwoNF]
    {ρ : CasselsRelations.Arith.Places} {τ : QFinPlaces} {σ : QRealPlace}
    {U V : ℚ} {x y : Two X τ σ} {b q : ℕ} {a c : FourSelmer.Place.Point b}
    (u : Absolute.Complete X ρ) (E : Frame X (-U) V 0)
    (ha : b ≠ 0) (hb : q ≠ 0)
    (orth : ∀ p : ℕ, ∀ [Fact p.Prime], H p b q = 1)

omit [X.IsElliptic] [X.IsCharNeTwoNF] in
theorem representative (z : Two X τ σ) :
    ∃ v : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2), H1pi _ _ v = z.val :=
  QuotientAddGroup.mk'_surjective _ _

set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 200000
include E ha hb orth

theorem w_read (h : Represents x U V b 1 b) (g : Represents y U V q 1 q)
    (m : a.N = U+V) (n : c.N = U) (av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Site a c p)) :
    Site.Reads a c q (sgn (Split.first u x y)) := by
  obtain ⟨z,hz⟩ := representative x
  obtain ⟨w,hw⟩ := representative y
  exact inner_read (d:=Split.into X τ σ ρ 2 x) (f:=Split.into X τ σ ρ 2 y)
    (a:=a) (c:=c) u hz hw E E.view (w_axis E hz h ha) ha hb
    (by rw [m];ring) (by rw [n];ring) orth (w_axis E hw g hb) av

theorem y_read (h : Represents x U V b b 1) (g : Represents y U V q q 1)
    (m : a.N = -(U+V)) (n : c.N = -V) (av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Site a c p)) :
    Site.Reads a c q (sgn (Split.first u x y)) := by
  obtain ⟨z,hz⟩ := representative x
  obtain ⟨w,hw⟩ := representative y
  exact inner_read (d:=Split.into X τ σ ρ 2 x) (f:=Split.into X τ σ ρ 2 y)
    (a:=a) (c:=c) u hz hw E.flip E.flip.view (y_axis E hz h ha) ha hb
    (by rw [m];ring) (by rw [n];ring) orth (y_axis E hw g hb) av

theorem wy_read (h : Represents x U V b 1 b) (g : Represents y U V q q 1)
    (m : a.N = U+V) (n : c.N = U) (av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (MSite a V p)) :
    MSite.Reads a V q (sgn (Split.first u x y)) := by
  obtain ⟨z,hz⟩ := representative x
  obtain ⟨w,hw⟩ := representative y
  exact mixed_read (d:=Split.into X τ σ ρ 2 x) (f:=Split.into X τ σ ρ 2 y)
    (a:=a) (c:=c) u hz hw E E.view (w_axis E hz h ha) ha hb
    (by rw [m];ring) (by rw [n];ring) orth (y_axis E hw g hb) (sub_zero _) av

#print axioms w_read
#print axioms y_read
#print axioms wy_read
end FourSelmer.Bridge
