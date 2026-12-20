module

public import CasselsArithmetic.DeltaGlobal

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace EveryPlace
open Primes CasselsRelations.Frame
variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

variable {I : Type} [Fintype I] {o : Old I}
  (a : Admissible o D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

section
variable {p : ℕ} [Fact p.Prime] (odd : 2 < p) (np : p ≠ 5)
    (sq5 : IsSquare (5:ZMod p))
include odd np sq5

omit odd np sq5 in
theorem three : ∀ z : ZMod 3, z^2 ≠ 5 := by decide

theorem over_five : 5 < p := by
  have pr := (Fact.out : p.Prime)
  have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr)
  have h3 : p ≠ 3 := by
    intro he
    subst p
    obtain ⟨z,i⟩ := sq5
    exact three _ ((sq z).trans i.symm)
  omega

theorem at_split : IsSquare (5:ℚ_[p]) := by
  have pr := (Fact.out : p.Prime)
  have five : (5:ZMod p) ≠ 0 := by
    simpa using nz pr ((Nat.coprime_primes pr (by decide : Nat.Prime 5)).mpr np)
  have m := (unit_square odd (u := 5) (by rw [map_ofNat];exact five)).mpr (by rw [map_ofNat];exact sq5)
  rwa [show ((5:ℤ_[p]):ℚ_[p]) = 5 by simpa using PadicInt.coe_natCast (p := p) 5] at m
end

include a c b v w
/-- Comparison at all odd places does not use an aligned tail or a rank hypothesis. -/
theorem odd_image {p : ℕ} [Fact p.Prime] (odd : 2 < p)
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p]) : Compatible h k hg ι := by
  by_cases np : p = 5
  · subst p
    exact five_compatible h k hg c b ((a.2.2.of_dvd o.dvd).trans o.class40) ι
  by_cases sq5 : IsSquare (5:ZMod p)
  case neg =>
    exact compare_marks h k hg ι (inert_image_admissible h c a v odd sq5)
      (inert_image_admissible k b a w odd sq5)
  have j := at_split odd np sq5
  by_cases dv : p ∣ D
  · exact divisor_compatible h k hg ι (over_five odd np sq5) a.2.1 dv
      (avoid_admissible a v dv) (avoid_admissible a w dv) j
  obtain ⟨u,hu⟩ := j
  have e : u^2 = 5 := (sq u).trans hu.symm
  intro z
  rw [unit_plane_admissible e odd np dv b a w k,unit_plane_admissible e odd np dv c a v h,
    carry_second,fstRead,carry_first]

theorem compatible (τ : Places) (i : Place) : Compatible (K := Loc i) h k hg (τ i) := by
  cases i with
  | real => exact real_compatible h k hg (τ .real)
  | finite p hp =>
    by_cases q : p = 2
    · subst p
      exact dyadic_compatible h k hg c b ((a.2.2.of_dvd o.dvd).trans o.class40)
        (τ (.finite 2 hp))
    let _ : Fact p.Prime := ⟨hp⟩
    exact odd_image h k hg a c b v w (p:=p) (lt_of_le_of_ne hp.two_le (Ne.symm q))
      (τ (.finite p hp))

theorem transport (τ : Places)
    (x : H1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)) :
    explicitCoeff1 _ _ (matchTwo h k hg) continuous_of_discreteTopology x ∈
      (Xcurve s D).selmerGroup (L := Loc) τ 2 ↔
    x ∈ (Xcurve r D).selmerGroup (L := Loc) τ 2 := by
  rw [(Xcurve s D).mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L := Loc) τ (two_unit ℚ),
      (Xcurve r D).mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L := Loc) τ (two_unit ℚ)]
  apply forall_congr'
  intro i
  rw [← restrict_natural]
  exact compatible h k hg a c b v w τ i _

end EveryPlace
end
end CasselsRelations.Arith
