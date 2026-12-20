module

public import CasselsArithmetic.OldUnitFull

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace OldUnit
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [pp : Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "C" => SeparableClosure ℚ_[p]
local notation "V" => valuation (SeparableClosure ℚ_[p])
local notation "ι" => algebraMap ℚ_[p] (SeparableClosure ℚ_[p])
local notation "G" => AbsoluteGaloisGroup ℚ_[p]
variable {X : WeierstrassCurve ℚ_[p]}
open Mixed Delta
open ResiduePair
variable [X.IsElliptic] {T : X.TorsionCoeff 2} {s t : AbsoluteGaloisGroup ℚ_[p]} {d : ℚ_[p]}
local notation "M" => X.TorsionCoeff 2

variable {Y : WeierstrassCurve ℚ_[p]} [Y.IsElliptic] {m : Mark X Y}
    {x : Z1 (AbsoluteGaloisGroup ℚ_[p]) (X.TorsionCoeff 2)} {y : X.TorsionCoeff 2}
local notation "Z" => Z1 G (X.TorsionCoeff 2)

def Effect (m : Mark X Y) (s : G) (x : Z) (y : M) (b : F) : Prop :=
  ∀ a : Lift x, a.onCurve m → ∃ R : M,
    a.a.val s = up X R ∧ ResiduePair.bit X R y = b

theorem mark_bit (v w : M) : ResiduePair.bit Y (m.two v) (m.two w) = ResiduePair.bit X v w := by
  by_cases a : v = 0
  · simp [a]
  rw [bit_test a,bit_test (mt (map_eq_zero_iff _ m.injective).mp a)]
  exact test_preserved m _ _ rfl w

set_option maxHeartbeats 700000 in
theorem effect_of_collision {U : Y.TorsionCoeff 2} (b : Collision U d) (o : 2 < p)
    (k : Tame (p := p) s) (j : Generator (p := p) t)
    (a : Full Y) (e : Split Y) (v : x.val s = 0) :
    Effect m s x y ((d.valuation : F) *
      ResiduePair.bit Y U (m.two (x.val t)) * ResiduePair.bit Y U (m.two y)) := by
  rintro f ⟨Q,c⟩
  have z : (2:ℕ) • f.a.val s = 0 := by rw [f.twice,v,map_zero]
  let R := cut (f.a.val s) z
  have h : s • Q = Q + (m.two R).val := by
    change _ = Q + (m.f (f.a.val s)).val
    rw [c,add_sub_cancel]
  have i : t • (Q+Q) = Q+Q + (m.two (x.val t)).val := by
    have r : (2:ℕ) • m.f (f.a.val t) = up Y (m.two (x.val t)) := by
      rw [← map_nsmul,f.twice,m.on_two]
    have l := congrArg Subtype.val r
    rw [AddSubgroup.coe_nsmul,c,smul_sub,smul_comm (2:ℕ),two_smul] at l
    exact sub_eq_iff_eq_add'.mp l
  refine ⟨R,rfl,?_⟩
  rw [← mark_bit (m := m)]
  exact b.full o k (a.witness e o k j b.smooth.nz) Q _ _ h i _

omit [Y.IsElliptic] in
theorem effect_of_good [WeierstrassCurve.IsIntegral 𝒪[K] Y]
    [(integralModel 𝒪[K] Y).IsElliptic] (o : 2 < p) (k : Tame (p := p) s) :
    Effect m s x y 0 := by
  intro a w
  have t : ¬ p ∣ 4 := fun e => LocalEight.two_small o (pp.out.dvd_of_dvd_pow (n := 2) e)
  exact ⟨0,(silent (padic_residue_ne_zero t) w s k.1).trans (map_zero _).symm,by simp⟩


omit [Y.IsElliptic] in
theorem relative {W : WeierstrassCurve K} {r : Mark X W}
    (e : Split X) (a : Isotropic X) (k : Tame (p := p) s) (j : Generator (p := p) t)
    {z : Z} (v : ∀ g ∈ inert K, z.val g = 0) {c : Br K} (l : Value m r x z c)
    {b d' : F} (u : Effect m s x (z.val t) b) (w : Effect r s x (z.val t) d') :
    invMap K c = ZMod.toRatAddCircle 2 (d'+b) := by
  obtain ⟨i,h,n,q,rfl⟩ := l
  obtain ⟨R,f,g⟩ := u i n
  obtain ⟨S,y,m⟩ := w h q
  have r : (diff i h).val s = S-R := inj X (by rw [diff_eq,f,y,map_sub])
  rw [Delta.term,symmetric_weil,ResiduePair.invariant e a k j z _ v,r,ResiduePair.symmetric,
    map_sub,AddMonoidHom.sub_apply,g,m,sub_eq_add_neg,show -b = b by
      rcases binary b with rfl|rfl <;> decide]


end OldUnit
end
end CasselsRelations.Arith
