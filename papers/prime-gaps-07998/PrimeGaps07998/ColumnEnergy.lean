import PrimeGaps07998.GridCost
import PrimeGaps07998.PrefixError
import PrimeGaps07998.Reduction

/-! A uniform harmonic bound on the actual column for fixed J.
No rate uniform in the grid parameter is needed for the archimedean terms. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps
open Finset

theorem harm_positive (N : ℕ) (f : Column) : 0 ≤ harm N f f :=
  sum_nonneg fun _ _ => div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)

theorem harm_sum {ι : Type*} (S : Finset ι) (g : ι → Column) (N : ℕ) :
    harm N (∑ i ∈ S, g i) (∑ i ∈ S, g i) ≤
      S.card * ∑ i ∈ S, harm N (g i) (g i) := by
  unfold harm
  rw [sum_comm (s := S), Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  simp only [Finset.sum_apply, ← Finset.sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => g i n)
  simpa only [one_mul,one_pow,sum_const, nsmul_eq_mul, mul_one,sq] using hh

theorem harm_combine (N : ℕ) (f g : Column) (a : ℝ) :
    harm N (f + a • g) (f + a • g) ≤
    2 * harm N f f + 2*a^2 * harm N g g := by
  unfold harm
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (f n - a*g n)]) (Nat.cast_nonneg _)

namespace Mesh
variable {J : ℕ} {a r L : ℝ} {S : Mask}

theorem harm_whole (hL : 100 ≤ L) {K : Finset ℕ} (hk : K ⊆ Pair.ids (cutoff L H)) :
    harm (cutoff L β) (whole K L) (whole K L) ≤ 10 := by
  have hl : 0 < L := by linarith
  apply SecondPrefix.norm (N := cutoff L β) _ hL (cutoff_mono hl.le (by norm_num [β]))
  exact Or.inr ⟨K,fun _ => 1,hk.trans (Icc_subset_Icc_right
    (cutoff_mono hl.le (by norm_num [H]))),fun _ _ => by norm_num,rfl⟩

theorem harm_cell (hL : 100 ≤ L) {K : Finset ℕ} (hk : K ⊆ Pair.ids (cutoff L H)) (y z : ℝ) :
    harm (cutoff L β) (cell L y z K) (cell L y z K) ≤ 10 := by
  refine le_trans ?_ (harm_whole hL hk)
  refine sum_le_sum fun n _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [cell]
  split_ifs
  · exact le_rfl
  · exact (zero_mul _).le.trans (mul_self_nonneg _)

theorem harm_grid (hL : 100 ≤ L) (s : Grid J a r) (hv : Valid L a r S) :
    harm (cutoff L β) (s.col L S) (s.col L S) ≤ (s.keys.card:ℝ)^2 * 10 := by
  unfold Grid.col
  refine (harm_sum _ _ _).trans ?_
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  have hi' := s.inside i hi
  exact harm_cell hL (hv _ hi'.1 (hi'.2.1.trans hi'.2.2)) _ _

end Mesh

def columnBound (J : ℕ) : ℝ := 10000 * (1+(J:ℝ)^2)

theorem total_harm {L : ℝ} (hL : 100 ≤ L) {J : ℕ} (hj : 0 < J) :
    harm (cutoff L β) (columnsAt L J).total (columnsAt L J).total ≤ columnBound J := by
  have hl : 0 < L := by linarith
  let C := columnsAt L J
  let N := cutoff L β
  have hv : harm N C.V C.V ≤ (↑(3*J:ℕ):ℝ)^2 * 10 := by
    have h := Mesh.harm_grid hL (Mesh.Vgrid hj) (Mesh.valid_V hl)
    rwa [Mesh.col_V,Mesh.size_V] at h
  have he : harm N C.E C.E ≤ (J:ℝ)^2 * 10 := by
    have h := Mesh.harm_grid hL (Mesh.Egrid hj) (Mesh.valid_E hl)
    rwa [Mesh.col_E,Mesh.size_E] at h
  have ha : harm N C.A C.A ≤ 10 := Mesh.harm_whole hL (Pair.Asub hl)
  have hw : harm N C.W C.W ≤ 10 := Mesh.harm_whole hL (Pair.Wsub _ _)
  have hu : harm N unitCol unitCol ≤ 10 :=
    SecondPrefix.norm (.inl rfl) hL (cutoff_mono hl.le (by norm_num [β]))
  have h1 := harm_combine N C.A C.V (-1)
  have h2 := harm_combine N unitCol C.U (-β⁻¹)
  have h3 := harm_combine N C.base C.W (-1)
  have h4 := harm_combine N (C.base - C.W) C.E 1
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at h1 h2 h3 h4
  change harm N C.total C.total ≤ columnBound J
  unfold Columns.total columnBound
  unfold Columns.base at h3 h4 ⊢
  unfold Columns.U at h2 h3 h4 ⊢
  norm_num [β] at h2 hv h3 h4 ⊢
  linarith only [hv,he,ha,hw,hu,h1,h2,h3,h4,sq_nonneg (J:ℝ)]

end PrimeGaps
