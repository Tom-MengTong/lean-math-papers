import PrimeGaps07998.Grid

/-! The middle partition occurs, unchanged, in both columns. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset

theorem first_ok : Slice 0 (3/100) :=
  ⟨le_rfl,by norm_num,by norm_num [b,β,c]⟩
theorem mid_ok : Slice (3/100) (17/100) :=
  ⟨by norm_num,by norm_num,by norm_num [b,β,c]⟩
theorem last_ok : Slice (17/100) b :=
  ⟨by norm_num,by norm_num [b,β,c],le_rfl⟩
theorem full_ok : Slice 0 b :=
  ⟨le_rfl,by norm_num [b,β,c],le_rfl⟩

variable {J : ℕ} (hj : 0 < J)

def Egrid : Grid J (3/100) (17/100) := regular hj mid_ok

def Vgrid : Grid J 0 b :=
  ((regular hj first_ok).join (Egrid hj) first_ok.order mid_ok.order).join
    (regular hj last_ok) last_ok.left last_ok.order

theorem col_E (L : ℝ) : (Egrid hj).col L (rangeE L) = columnE L J := rfl

theorem col_V (L : ℝ) : (Vgrid hj).col L (rangeV L) = columnV L J := by
  rw [Vgrid,join_col,join_col]
  rfl

theorem size_E : (Egrid hj).keys.card = J := card_range J

theorem size_V : (Vgrid hj).keys.card = 3*J := by
  simp only [Vgrid,Grid.join,Egrid,regular,card_disjSum,card_range]
  omega

end PrimeGaps.Mesh
