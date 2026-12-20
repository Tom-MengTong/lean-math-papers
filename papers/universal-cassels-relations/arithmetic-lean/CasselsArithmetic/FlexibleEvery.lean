module

public import CasselsArithmetic.FlexibleSupport

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Flexible
open Primes CasselsRelations.Frame
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => model (-2*coeffA r D) (coeffT r D)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

include c a v s

/-- Both scalar Selmer tests at an arbitrary admissible twist. This
proof uses the actual split primes, without any matrix alignment. -/
theorem local_iff (w : J → F) (α : F) :
    let _ : (Y).IsElliptic := h.elliptic.1
    let _ : (X).IsElliptic := h.elliptic.2
    (everywhere (-2*coeffA r D) (coeffT r D) (scalar q α 0 w) ↔
      α = 0 ∧ passes D q w α 0) ∧
    (everywhere (coeffA r D) (coeffB r D) (scalar q α 0 w) ↔
      α = dot (eps ∘ q) w ∧ passes D q w α 1) := by
  dsimp only
  let _ : (Y).IsElliptic := h.elliptic.1
  let _ : (X).IsElliptic := h.elliptic.2
  let z := scalar q α 0 w
  have t := s.sp
  have nz : z ≠ 0 := mul_ne_zero (by unfold sign;split <;>norm_num)
    (Int.natCast_ne_zero.mpr (t.magnitude w).ne')
  have n2 : (z:ℚ_[2]) ≠ 0 := by exact_mod_cast nz
  have eq := (a.2.2.of_dvd o.dvd).trans o.class40
  have inf := at_infinity h (by exact_mod_cast nz : (z:ℝ) ≠ 0)
  have dy := source_two (r := r) c eq n2 (by unfold z;rw [t.four];exact sign_cases _)
  have two := target_two c eq n2 (t.all_target w α)
  have old (p : ℕ) [Fact p.Prime] (out : ∀ j, p ≠ q j) (np : p ≠ 2) :
      hit (coeffA r D) (coeffB r D) (z:ℚ_[p]) ∧
      hit (-2*coeffA r D) (coeffT r D) (z:ℚ_[p]) := by
    by_cases five : p = 5
    · subst p
      have m : (z:ℚ_[5]) ≠ 0 := by exact_mod_cast nz
      exact ⟨hit_square m (t.at_five w α), hit_square m (t.at_five w α)⟩
    have p2 := (Fact.out : p.Prime).two_le
    have y := odd_hits_admissible h c a v (show 2 < p by omega) five
      (off s out) (t.off_support w α out)
    rw [PadicInt.coe_intCast] at y
    exact y
  have away (i : J) : Away r (q i) := by
    let _ : Fact (q i).Prime := ⟨t.pr i⟩
    exact avoid_admissible a v (t.dv i)
  have same (u) := (split_image_iff h t away w α u).trans (pointTests_iff h t w α u)
  rw [← same 0,← same 1]
  simp only [splitImage,ite_true,one_ne_zero,ite_false,represented]
  constructor
  · constructor
    · exact fun e => ⟨(t.infinity w α).mp (inf.1.mp e.1), fun j _ => e.2 (q j)⟩
    rintro ⟨p,sp⟩
    refine ⟨inf.1.mpr ((t.infinity w α).mpr p),?_⟩
    intro p inst
    by_cases j : ∃ j, p = q j
    · obtain ⟨j,rfl⟩ := j
      exact sp j
    push Not at j
    by_cases y : p = 2
    · subst p; exact two
    exact (old p j y).2
  · constructor
    · exact fun e => ⟨(t.dyadic w α).mp (dy.mp (e.2 2)),fun j _ => e.2 (q j)⟩
    rintro ⟨k,sp⟩
    refine ⟨inf.2,?_⟩
    intro p inst
    by_cases j : ∃ j, p = q j
    · obtain ⟨j,rfl⟩ := j
      exact sp j
    push Not at j
    by_cases y : p = 2
    · subst p;exact dy.mpr ((t.dyadic w α).mpr k)
    exact (old p j y).1

end Flexible
end
end CasselsRelations.Arith
