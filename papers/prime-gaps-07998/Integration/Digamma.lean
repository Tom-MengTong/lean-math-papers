import PrimeGaps07998.GammaSeries
import PrimeGaps07998.Vertical
import Zeta23.GammaFacts.Mu

/-! We subtract the zero-height series before transforming. -/
noncomputable section
namespace PrimeGaps.PositiveSide
open Zeta23.MuFields

theorem gammaSeries : GammaSeries := by
  intro t
  have hp : (0:ℝ) < 1/4 := by norm_num
  have hl : (1:ℝ)/4 < 1 := by norm_num
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,weight_at_half,re_digamma_vertical hp hl]
  have hs := (summable_re_terms hp hl (t/2)).hasSum.sub
    (summable_re_terms hp hl (0/2)).hasSum
  simp only [index,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,gap,poisson]
  have hh := hs.congr_fun (g := fun n : ℕ =>
    ((↑n:ℝ)+1+1/4) / (((↑n:ℝ)+1+1/4)^2 + (0/2)^2)
    - ((↑n:ℝ)+1+1/4) / (((↑n:ℝ)+1+1/4)^2 + (t/2)^2)) (fun n => by ring)
  convert hh using 1
  ring

#print axioms gammaSeries
end PrimeGaps.PositiveSide
