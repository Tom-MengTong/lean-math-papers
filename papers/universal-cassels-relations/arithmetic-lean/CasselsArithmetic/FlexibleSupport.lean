module

public import CasselsArithmetic.AtlasSupport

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

variable {p : ℕ} [Fact p.Prime]
include s in
omit [Fintype J] in
theorem off (out : ∀ i, p ≠ q i) : ¬ (p ∣ D ∧ nb p 5 = 0) := by
  intro t
  obtain ⟨i,e⟩ := (s.all p Fact.out).mp t
  exact out i e.symm

include c a v s
omit [Fintype J] in
theorem parity (np : p ≠ 5) (out : ∀ i, p ≠ q i) (z : ℚ_[p]) :
    let _ : (Y).IsElliptic := h.elliptic.1
    let _ : (X).IsElliptic := h.elliptic.2
    (hit (coeffA r D) (coeffB r D) z → EvenVal z) ∧
    (hit (-2*coeffA r D) (coeffT r D) z → EvenVal z) := by
  dsimp only
  by_cases h2 : p = 2
  · subst p
    exact two_parity h c ((a.2.2.of_dvd o.dvd).trans o.class40) z
  have odd : 2 < p := by have := (Fact.out : p.Prime).two_le;omega
  by_cases d : p ∣ D
  · exact inert_both_admissible h a v odd np d
      (fun sq => off s out ⟨d,nb_zero.mpr (by simpa using sq)⟩) z
  exact outside_admissible h c a v odd np d z

omit [Fact p.Prime] in
theorem exhausted :
    let _ : (Y).IsElliptic := h.elliptic.1
    let _ : (X).IsElliptic := h.elliptic.2
    Exhausts q (coeffA r D) (coeffB r D) ∧ Exhausts q (-2*coeffA r D) (coeffT r D) := by
  dsimp only
  exact ⟨fun z sf e => supported s.sp sf fun p _ np out =>
      (parity h c a v s np out (z:ℚ_[p])).1 (e.2 p),
    fun z sf e => supported s.sp sf fun p _ np out =>
      (parity h c a v s np out (z:ℚ_[p])).2 (e.2 p)⟩

end Flexible
end
end CasselsRelations.Arith
