import PrimeGaps07998.InteriorInput
import PrimeGaps07998.FromE

/-!
# All fifteen entries of the actual five-column cost

The finite error bound is obtained on each grid before taking limits.
The order of the two limits is M first at each fixed J, then J.
-/
noncomputable section
namespace PrimeGaps
open Mesh Filter

variable {J : ℕ} {L ε : ℝ}

theorem Mesh.reserve (hJ : 0 < J) (hL : 0 < L) :
    20/J + 1000/L + 40000*(J:ℝ)^2/L ≤ budget J L := by
  have h1 : 0 ≤ (1:ℝ)/J := by positivity
  have h2 : 0 ≤ (1:ℝ)/L := by positivity
  have h3 : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have h4 : (1:ℝ)/L ≤ (J:ℝ)^2/L :=
    div_le_div_of_nonneg_right (by nlinarith) hL.le
  simp only [budget,div_eq_mul_inv] at h1 h2 h4 ⊢
  linarith only [h1,h2,h4]

theorem all_interior (hL : 10^9 ≤ L) (hJ : 0 < J) (he : budget J L ≤ ε) :
    InteriorEntries L J ε := by
  have hl : 0 < L := by linarith
  have h0 : 100 ≤ L := by linarith
  have hr := (Mesh.reserve hJ hl).trans he
  have hn : 0 ≤ (1:ℝ)/J := by positivity
  have hp : 0 ≤ (1:ℝ)/L := by positivity
  have hq : 0 ≤ (J:ℝ)^2/L := by positivity
  simp only [div_eq_mul_inv] at hr hn hp hq
  constructor
  · have h := (Vgrid hJ).cost_upper (Vgrid hJ) h0 full_ok full_ok (valid_V hl) (valid_V hl)
    have hh := H_VV hl (Vgrid hJ)
    have ht := T_VV (Vgrid hJ) hl
    rw [col_V,size_V,Nat.cast_mul,Nat.cast_ofNat] at h
    rw [triangle_area]
    change cost (cutoff L β) L (columnV L J) (columnV L J) ≤ _
    simp only [div_eq_mul_inv] at h hh
    linarith only [h,hh,ht,hr,hn,hp,hq]
  · have h := (Egrid hJ).cost_upper (Vgrid hJ) h0 mid_ok full_ok (valid_E hl) (valid_V hl)
    have hh := H_EV hl (Egrid hJ) (Vgrid hJ)
    have ht := T_EV (Egrid hJ) (Vgrid hJ) hL
    have hu := T_VE (Vgrid hJ) (Egrid hJ) h0
    rw [col_E,col_V,size_E,size_V,Nat.cast_mul,Nat.cast_ofNat] at h
    change cost (cutoff L β) L (columnV L J) (columnE L J) ≤ _
    rw [cost.symm]
    simp only [div_eq_mul_inv] at h hh ht hu
    linarith only [h,hh,ht,hu,hr,hn,hp,hq]
  · have h := (Egrid hJ).cost_upper (Egrid hJ) h0 mid_ok mid_ok (valid_E hl) (valid_E hl)
    have hh := H_EE hl (Egrid hJ)
    have ht := T_EE (Egrid hJ) hL
    rw [col_E,size_E] at h
    change cost (cutoff L β) L (columnE L J) (columnE L J) ≤ _
    simp only [div_eq_mul_inv] at h hh ht
    linarith only [h,hh,ht,hr,hn,hp,hq]

theorem interior : InteriorInput := by
  intro ε he
  filter_upwards [eventually_budget he] with J hJ
  filter_upwards [hJ.2] with M hm
  exact all_interior hm.1 hJ.1 hm.2

theorem cross : CrossInput := interior.toMoving.toCross

theorem arithmetic_cost :
    (∀ᶠ J in atTop, IsBoundedUnder (· ≤ ·) atTop (qAt J)) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun J => limsup (qAt J) atTop) ∧
    limsup (fun J => limsup (qAt J) atTop) atTop ≤ 95887568/100000000 :=
  cross.lim_bound

end PrimeGaps
