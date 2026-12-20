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

abbrev Index (D : ℕ) :=
  {i : Fin (D+1) // i.val.Prime ∧ i.val ∣ D ∧ nb i.val 5 = 0}

def axis (D : ℕ) (i : Index D) := i.1.val

theorem nb_sq {p : ℕ} (e : nb p 5 = 0) : IsSquare (5:ZMod p) := by
  simpa using nb_zero.mp e

include a in
theorem indexing : ∃ l, Atlas.Split D (axis D) l := by
  have pr (i : Index D) : (axis D i).Prime := i.2.1
  have sq (i : Index D) : IsSquare (5:ZMod (axis D i)) := nb_sq i.2.2.2
  have large (i : Index D) : 5 < axis D i := by
    have m := (a.2.2.of_dvd o.dvd).trans o.class40
    have n2 : ¬ 2 ∣ D := by
      have w := m.of_dvd (by decide : 2 ∣ 40)
      rw [Nat.ModEq,show 13 % 2 = 1 by decide] at w
      exact fun e => by rw [Nat.mod_eq_zero_of_dvd e] at w; contradiction
    have n5 : ¬ 5 ∣ D := by
      have w := m.of_dvd (by decide : 5 ∣ 40)
      rw [Nat.ModEq,show 13 % 5 = 3 by decide] at w
      exact fun e => by rw [Nat.mod_eq_zero_of_dvd e] at w; contradiction
    have d : axis D i ∣ D := i.2.2.1
    have e : axis D i ≠ 2 := fun k => n2 (k ▸ d)
    let _ : Fact (axis D i).Prime := ⟨pr i⟩
    exact EveryPlace.over_five (by have := (pr i).two_le;omega)
      (fun k => n5 (k ▸ d)) (sq i)
  have root (i : Index D) : ∃ k, Root (axis D i) k := by
    let _ : NeZero (axis D i) := ⟨(pr i).ne_zero⟩
    obtain ⟨x,e⟩ := sq i
    exact ⟨x.val,by rw [Root,ZMod.natCast_zmod_val,pow_two,e]⟩
  choose l hl using root
  refine ⟨l,⟨a.2.1,pr,large,fun i => i.2.2.1,
    fun _ _ e => Subtype.ext (Fin.ext e),hl⟩,?_⟩
  intro p hp
  constructor
  · intro e
    exact ⟨⟨⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd a.1 e.1)⟩,hp,e⟩,rfl⟩
  rintro ⟨i,rfl⟩
  exact i.2.2

end Flexible
end
end CasselsRelations.Arith
