import LimitProducts
open Finset Filter Topology
noncomputable section
namespace FourSelmer.Flip
local notation "q" => ((2:ℝ)⁻¹)

theorem law_limit (r j : ℕ) :
    Tendsto (fun n : ℕ => (law (r+2*n) j:ℝ)) atTop (𝓝 (parityLaw r j)) := by
  unfold parityLaw
  split
  next he =>
    have ht : Tendsto (fun n : ℕ => r+2*n) atTop atTop :=
      tendsto_atTop.2 fun k => (eventually_ge_atTop k).mono fun n hn => by omega
    have ht' : Tendsto (fun n : ℕ => (r+2*n-j)/2) atTop atTop :=
      tendsto_atTop.2 fun k => (eventually_ge_atTop (k+j)).mono fun n hn => by omega
    have hd : (0:ℝ) < (D j:ℝ) := lt_of_lt_of_le (by norm_num) (D_bounds.1 j)
    have he' : (0:ℝ) < prodLimit E := lt_of_lt_of_le (by norm_num) E_bounds.2.1
    have ha := (tendsto_const_nhds (x := q^j.choose 2) |>.mul (D_bounds.2.2.comp ht)).div
      (tendsto_const_nhds (x := (D j:ℝ)) |>.mul (E_bounds.2.2.comp ht')) (by positivity)
    rw [show 2*mu j = q^j.choose 2 * prodLimit D / ((D j:ℝ) * prodLimit E) by
      unfold mu rho; field_simp]
    apply ha.congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [paper_kernel,ite_eq_left (by omega)]
    simp
  next he =>
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [paper_kernel,ite_eq_right (by omega),Rat.cast_zero]

#print axioms law_limit
end FourSelmer.Flip
