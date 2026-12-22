import TangentSite
import RamRatio

/-! The same local point is used for both tangents. At a split prime
its common coordinate is the negative of the chosen square root. -/
open FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {A p q : ℕ} [Fact p.Prime] (a c : Point A)

theorem tangent_split (b : Choices) (e : SplitAt A p) (hq : q ≠ 0) :
    ∃ z : Site a c p, z.symbol q = a.symbol b q p * c.symbol b q p := by
  let r : ℚ_[p] := root b e
  have hr : r^2 = A := root_field b e
  have hn : r ≠ 0 := lift_nz (by
    rw [root_res]; exact b.ne e.1 e.sign)
  refine ⟨⟨-r,1,1,0,by simp [hr],by simp [hr],
    by rw [Point.tangent_at a hr]; exact mul_ne_zero (neg_ne_zero.mpr hn) (a.val_ne hr),
    by rw [Point.tangent_at c hr]; exact mul_ne_zero (neg_ne_zero.mpr hn) (c.val_ne hr)⟩,?_⟩
  simp only [Site.symbol,Point.symbol,dite_eq_left e,Point.tangent_at _ hr,H_mul]
  rw [mul_mul_mul_comm,H_self (neg_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hq),one_mul]

theorem at_ram (hp : p ≠ 2) (ha : Squarefree A) (hd : p ∣ A) (hq : q ≠ 0)
    (h₁ : ‖(a.N:ℚ_[p]) / A‖ = 1) (h₂ : ‖(c.N:ℚ_[p]) / A‖ = 1) :
    ∃ z : Site a c p, z.symbol q = 1 := by
  obtain ⟨v,he,hn,hv⟩ := ram_value a hp ha hd h₁
  obtain ⟨w,hf,hm,hw⟩ := ram_value c hp ha hd h₂
  refine ⟨⟨0,v,w,1,he,hf,hn,hm⟩,?_⟩
  have hq' : (q:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hq
  simp only [Site.symbol,hv _ hq',hw _ hq']
  exact H_self (mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne_zero) (by norm_num)) hq'

theorem at_infinity (b : ℝˣ) (hq : 0 < q) :
    TauCeti.hilbertSymbol b (Units.mk0 (q:ℝ) (by positivity)) = 1 := by
  apply TauCeti.hilbertSymbol_eq_one_of_isSquare_right
  apply Units.isSquare_coe_iff.mp
  exact ⟨Real.sqrt q,(Real.mul_self_sqrt (by positivity : 0 ≤ (q:ℝ))).symm⟩

#print axioms tangent_split
#print axioms at_ram
#print axioms at_infinity
end
end FourSelmer.Place
