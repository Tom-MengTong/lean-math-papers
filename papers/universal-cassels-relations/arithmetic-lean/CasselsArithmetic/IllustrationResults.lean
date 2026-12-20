module

public import CasselsArithmetic.IllustrationAttain
public import CasselsArithmetic.PaperInstalled

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Illustration
open Primes CasselsRelations.Frame SquareTest
variable {rs : List Row} {d : ℕ} {g : Closure}
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 42000

open Atlas MainResult

def family (c : Certificate rs d) (p : 0 < rs.length) :
    ListData (oldData c) rs.get Paper.five chosenPlaces :=
  ⟨⟨0,p⟩,Paper.five_sq,row_data c,all_primes c,Paper.lifts _ _ _⟩

def Result (c : Certificate rs d) (p : 0 < rs.length) (m : ℕ) : Prop :=
  let h := family c p
  (∀ u : Coeff rs,
    ((∀ D (a : Admissible (oldData c) D), Atlas.Rel (twist h a) u) ↔
      u ∈ CasselsRelations.line rs) ∧
    (u ∉ CasselsRelations.line rs → (Failures h 2 u).Infinite)) ∧
    (detects_all c h m).Infinite

theorem of_optimal (c : Certificate rs d) (p : 0 < rs.length)
    {m : ℕ} (o : Optimal rs m) : Result c p m :=
  ⟨line_only c (family c p),attain c (family c p) o⟩

theorem forty_two : Result L42.certificate (by rw [L42.size];decide) 10 :=
  of_optimal _ _ list42.2

theorem seventy_six : Result L76.certificate (by rw [L76.size];decide) 14 :=
  of_optimal _ _ list76.2

end Illustration
end
end CasselsRelations.Arith
