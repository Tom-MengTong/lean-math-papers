module

public import VisibilityTwins.Descent
public import Mathlib.Tactic.Primality

@[expose] public section

/-! A non-vacuous specialization using Lucas certificates. -/
namespace VisibilityTwins.Example

theorem primeU : Nat.Prime 4410139 := by
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2,3,601,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]}])

theorem primeV : Nat.Prime 8419331 := by
  primality (cert := .witnesses [
    .lucas {root := 2, primeFactors := [2,5,841933]},
    .lucas {root := 5, primeFactors := [2,3,7,13,257]}])

set_option maxHeartbeats 800000 in
theorem primeQ : Nat.Prime 11262355840986928502924161 := by
  primality (cert := .witnesses [
    .lucas {root := 14, primeFactors := [2,3,5,2262529,288065568998593]},
    .lucas {root := 14, primeFactors := [2,3,491]},
    .lucas {root := 10, primeFactors := [2,3,7,11,19,31,3675713]},
    .lucas {root := 3, primeFactors := [2,79,727]}])

def witness : Input where
  U := 4410139
  V := 8419331
  q := 11262355840986928502924161
  Uprog := ⟨11,by decide⟩
  Vprog := ⟨21,by decide⟩
  pos := by decide
  eqn := by decide
  primeU := primeU
  primeV := primeV
  primeQ := primeQ
  uv := by decide
  uq := by decide
  vq := by decide

theorem example_descent :
    witness.D = 418176002531612163503153422925373834449 ∧
    ∀ d : ℤ, Squarefree d → (witness.Everywhere d ↔ d = 1 ∨ d = 65) :=
  ⟨by decide,witness.descent_iff⟩

end VisibilityTwins.Example
