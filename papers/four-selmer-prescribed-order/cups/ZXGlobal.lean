import ZXFinite
import ZWRead

/-! Signs of global cohomological pairings with axis representatives.
The same global four-lift, constructed before varying the completion,
works at all finite places and at the real place. -/
noncomputable section
open WeierstrassCurve TauCeti ContCohomology CasselsRelations.Arith
namespace FourSelmer.Bridge
open Delta FourSelmer.Place FourSelmer.Replace
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] {e i j : ℚ}
    {T U V : X.TorsionCoeff 2} {ρ : CasselsRelations.Arith.Places}
    {x y : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
    {b q : ℕ} {a c : FourSelmer.Place.Point b}
local notation "C" => SeparableClosure ℚ
local notation "r" => algebraMap ℚ C
local notation "S" => X.selmerGroup (L:=Loc) ρ 2

theorem align {E I : ℚ} (l : a.N = I-E) : (a.N:C) = r I - r E := by
  rw [←map_sub,←l];simp

variable (u : Absolute.Complete X ρ) {d f : X.selmerGroup (L:=Loc) ρ 2}
    (hx : H1pi _ _ x = d.val) (hy : H1pi _ _ y = f.val)
    (E : Frame X e i j)
    (D : View T U V (algebraMap ℚ (SeparableClosure ℚ) e) (algebraMap ℚ (SeparableClosure ℚ) i) (algebraMap ℚ (SeparableClosure ℚ) j)) (h : OnAxis x T b)
    (ha : b ≠ 0) (hb : q ≠ 0) (l : a.N = i-e) (n : c.N = j-e)
    (orth : ∀ p : ℕ, ∀ [Fact p.Prime], H p b q = 1)
include hx hy E D h ha hb l n orth
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

theorem inner_read (g : OnAxis y T q)
    (av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Site a c p)) :
    Site.Reads a c q (sgn (Absolute.pairing u d f)) := by
  obtain ⟨_,_,src⟩ := h.take ha
  obtain ⟨_,_,dst⟩ := g.take hb
  obtain ⟨F,chosen⟩ := D.choose src (align l) (align n)
  apply observe u d f hx hy F (dst.real (ρ .real))
  intro p hp
  let ι : C →ₐ[ℚ] SeparableClosure ℚ_[p] := ρ (.finite p hp.out)
  have z := chosen.toPlace ι (E.localize ι)
  exact z.internal (dst.loc ι) ha hb (orth p) (av p)

theorem mixed_read (g : OnAxis y U q) {R : ℚ} (k : i-j = R)
    (av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (MSite a R p)) :
    MSite.Reads a R q (sgn (Absolute.pairing u d f)) := by
  obtain ⟨_,_,src⟩ := h.take ha
  obtain ⟨_,_,dst⟩ := g.take hb
  obtain ⟨F,chosen⟩ := D.choose src (align l) (align n)
  apply observe u d f hx hy F (dst.real (ρ .real))
  intro p hp
  let ι : C →ₐ[ℚ] SeparableClosure ℚ_[p] := ρ (.finite p hp.out)
  have z := chosen.toPlace ι (E.localize ι)
  exact z.mixed (dst.loc ι) ha hb (orth p) (by rw [l,n,←k];ring) (av p)

#print axioms inner_read
#print axioms mixed_read
end FourSelmer.Bridge
