module

public import CasselsArithmetic.PaperModulus

@[expose] public section
namespace CasselsRelations.Arith.Paper
open Primes Classical
noncomputable section
variable {I : Type} [Fintype I] {x y : I → ℤ} {d : ℕ}

/-- The nonsquare conditions already exclude primes dividing the
chosen class. This also lets a certificate supply the unit hypothesis. -/
theorem input (a : ∀ i, Allowed (x i) (y i) d) (e : d ≡ 13 [MOD 40]) : Input x y d := by
  refine ⟨a,e, Nat.coprime_mul_iff_right.mpr
    ⟨coprime_congr e (by decide), Nat.Coprime.prod_right ?_⟩⟩
  intro p _
  obtain ⟨i,_,hp⟩ := Finset.mem_biUnion.mp (show p.val ∈ support x y from p.property)
  obtain ⟨pr,z,_⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.Coprime.symm
  apply pr.coprime_iff_not_dvd.mpr
  intro z'
  have v : ((d:ℤ):ZMod p.val) = 0 := by
    rw [Int.cast_natCast,ZMod.natCast_eq_zero_iff]
    exact z'
  rcases pr.dvd_mul.mp z with w|n
  · exact (a i).atW _ pr w (by rw [Int.cast_mul,v,mul_zero];exact ⟨0,by simp⟩)
  exact (a i).atN _ pr n (by rw [Int.cast_mul,v,mul_zero];exact ⟨0,by simp⟩)

end
end CasselsRelations.Arith.Paper
