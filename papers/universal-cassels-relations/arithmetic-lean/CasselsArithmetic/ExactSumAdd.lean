module

public import CasselsArithmetic.ExactSumPlaces

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ExactSum
open Delta _root_.NumberField IsDedekindDomain
set_option maxHeartbeats 1200000

theorem total_add {c d : MS.LocalBr} (u : Function.HasFiniteSupport (MS.finiteInv c))
    (v : Function.HasFiniteSupport (MS.finiteInv d)) :
    total (c+d) = total c + total d := by
  have p (a : Nat.Primes) :
      MS.finiteInv c a + MS.finiteInv d a = MS.finiteInv (c+d) a := by
    let _ : Fact a.val.Prime := ⟨a.property⟩
    exact (map_add (invMap ℚ_[a.val]) _ _).symm
  rw [total,total,total,Pi.add_apply,map_add,add_add_add_comm (infinity _) (∑ᶠ p, MS.finiteInv c p),
    ← finsum_add_distrib u v]
  simp_rw [p]

theorem total_two {c : MS.LocalBr} (u : Function.HasFiniteSupport (MS.finiteInv c))
    (w : ∀ v, (2:ℕ) • c v = 0) : (2:ℕ) • total c = 0 := by
  have g : c+c=0 := funext fun v => (two_nsmul _).symm.trans (w v)
  have z (p : Nat.Primes) : MS.finiteInv 0 p = 0 := by
    rw [finite_zero];rfl
  rw [two_nsmul,← total_add u u,g,total,Pi.zero_apply,map_zero,zero_add]
  simp only [z,finsum_zero]

theorem into {c : MS.LocalBr} (u : Function.HasFiniteSupport (MS.finiteInv c))
    (w : ∀ v, (2:ℕ) • c v = 0) :
    ∃ t, total c = ZMod.toRatAddCircle 2 t := by
  have h : total c ∈ (ZMod.toRatAddCircle 2).range := by
    rw [ZMod.toRatAddCircle_range, AddSubgroup.torsionBy.nsmul_iff]
    exact total_two u w
  obtain ⟨t,e⟩ := h
  exact ⟨t,e.symm⟩

end ExactSum
end
end CasselsRelations.Arith
