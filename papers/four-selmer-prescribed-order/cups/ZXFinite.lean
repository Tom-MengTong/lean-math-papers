import ZXView
import ZXSample
import ZWSymbol

/-! A Hilbert reading of a genuine local cell, using the selected
global lift. In each product the two factors use the very same point. -/
noncomputable section
open WeierstrassCurve TauCeti ContCohomology CasselsRelations.Arith
namespace FourSelmer.Bridge
open Delta FourSelmer.Place
variable {p : ℕ} [Fact p.Prime] {X : WeierstrassCurve ℚ_[p]} [X.IsElliptic]
    {T U V : X.TorsionCoeff 2} {e i j s t : SeparableClosure ℚ_[p]}
    {x y : Z1 (AbsoluteGaloisGroup ℚ_[p]) (X.TorsionCoeff 2)}
    {A B : CharBit ℚ_[p]} {b q : ℕ} {a c : FourSelmer.Place.Point b}
    {F : Lift x} {D : View T U V e i j} {R : ℚ}
local notation "K" => ℚ_[p]
local notation "L" => SeparableClosure K
local notation "φ" => algebraMap K L
set_option maxHeartbeats 1650000

theorem Chosen.internal (h : Chosen D a c F A s)
    (target : Signal y T q B t) (ha : b ≠ 0) (hb : q ≠ 0)
    (orth : H p b q = 1) (av : Nonempty (Site a c p)) :
    ∃ v : ℂ, (∃ f : Site a c p, f.symbol q = v) ∧ (v = 1 ∨ v = -1) ∧ SymbolAt F y v := by
  obtain ⟨f,r⟩ := inner_chart h.source.sq h.source.control.nz av
  have u := r.sample h.source.sq h.left h.right f.left f.right
  have l := to_line a h.source.sq h.left f.u f.v f.t
  have m := to_line c h.source.sq h.right f.u f.w f.t
  have z := inner_entry h.source.law D.first D.second D.third D.roots h.source.control u
    (norm_point a h.source.sq h.left) F h.α
    (l.trans_ne ((map_ne_zero_iff _ (φ).injective).mpr f.left_nz))
    (norm_point c h.source.sq h.right) h.β
    (m.trans_ne ((map_ne_zero_iff _ (φ).injective).mpr f.right_nz))
  rw [l,m,←map_mul] at z
  have k := mul_ne_zero f.left_nz f.right_nz
  have d : (q:K) ≠ 0 := Nat.cast_ne_zero.mpr hb
  exact ⟨_,⟨f,by rw [Site.symbol,H_mul]⟩,H_pm k d,
    to_symbol z D.trivial target.law (Nat.cast_ne_zero.mpr ha) d k
      (h.source.carries ha) (target.carries hb) orth⟩

theorem Chosen.mixed (h : Chosen D a c F A s)
    (target : Signal y U q B t) (ha : b ≠ 0) (hb : q ≠ 0)
    (orth : H p b q = 1) (lR : a.N-R = c.N) (av : Nonempty (MSite a R p)) :
    ∃ v : ℂ, (∃ f : MSite a R p, f.symbol q = v) ∧ (v = 1 ∨ v = -1) ∧ SymbolAt F y v := by
  obtain ⟨f,r⟩ := mixed_chart h.source.sq h.source.control.nz av
  have n := mixed_eq f
  rw [lR] at n
  have u := r.sample h.source.sq h.left h.right f.first n
  have l := to_line a h.source.sq h.left f.y f.z f.t
  have z := mixed_entry h.source.law D.first D.second D.third D.roots h.source.control u
    (norm_point a h.source.sq h.left) F h.α
    (l.trans_ne ((map_ne_zero_iff _ (φ).injective).mpr f.nz))
  have g : -(φ f.z + φ (-f.x)) = φ (f.x-f.z) := by rw [map_neg,map_sub];ring
  rw [l,g,mul_comm,←map_mul] at z
  have k := mul_ne_zero f.nz f.sep
  have d : (q:K) ≠ 0 := Nat.cast_ne_zero.mpr hb
  exact ⟨_,⟨f,by rw [MSite.symbol,H_mul]⟩,H_pm k d,
    to_symbol z D.trivial target.law (Nat.cast_ne_zero.mpr ha) d k
      (h.source.carries ha) (target.carries hb) orth⟩

#print axioms Chosen.internal
#print axioms Chosen.mixed
end FourSelmer.Bridge
