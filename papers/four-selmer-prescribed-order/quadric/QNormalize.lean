import QDetect
/-! A normalization bound without estimating Euler's totient. Sum the
first M moments at each mesh point. The origin alone contributes M. -/
open Finset
namespace FourSelmer.Arc.Farey
noncomputable section
variable {P M : ℕ}

lemma Grid.center (g : Grid P M) (x : Center P) : E (M * middle x) = 1 := by
  have hd : x.1.val ∣ M :=
    dvd_trans (dvd_mul_right x.1.val _) (g.dvd x.1 x.2)
  obtain ⟨k,hk⟩ := hd
  have hl : (0:ℝ) < x.1.val := by exact_mod_cast den_pos _
  apply E_one.mpr
  refine ⟨((k * (x.2 : ZMod x.1.val).val : ℕ) : ℤ),?_⟩
  rw [middle,posZ,hk]; push_cast; field_simp

lemma Grid.point (g : Grid P M) (x : Center P) (j : ℤ) :
    0 ≤ (Farey.moments M (middle x + j/M)).re := by
  rw [moments_re]
  · split <;> positivity
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast g.hm.ne'
  rw [mul_add,E_add,g.center,one_mul,mul_div_cancel₀ _ hm,E_int]

def origin (h : 0 < P) : Center P := ⟨⟨1,mem_Icc.mpr ⟨le_rfl,h⟩⟩,1⟩
lemma middle_origin (h : 0 < P) : middle (origin h) = 0 := by
  change ((1:ZMod 1).val:ℝ) / (↑(1:ℕ):ℝ) = 0
  rw [Subsingleton.elim (1:ZMod 1) 0,ZMod.val_zero,Nat.cast_zero,zero_div]

lemma Grid.normalize (g : Grid P M) : M ≤ size P M := by
  have hr := congrArg Complex.re g.moments
  simp only [sweep,Complex.re_sum,Complex.add_re,Complex.natCast_re] at hr
  have hat : ∀ (x : Center P) (j : ℕ), 0 ≤ (Farey.moments M (middle x + (j:ℝ)/M)).re :=
    fun x j => by simpa using g.point x j
  have hbt : ∀ (x : Center P) (j : ℕ), 0 ≤ (Farey.moments M (middle x - (j+1:ℝ)/M)).re := by
    intro x j
    simpa only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,neg_div,
      ←sub_eq_add_neg] using g.point x (-((j:ℤ)+1))
  suffices (M:ℝ) ≤ size P M by exact_mod_cast this
  rw [←hr]
  let c := origin g.hp
  have h0 : 0 ∈ range (upper M c) :=
    mem_range.mpr (Nat.div_pos (Nat.le_of_dvd g.hm (g.dvd _ _)) (width_pos _ _))
  refine le_trans ?_ (single_le_sum (fun x _ => add_nonneg
    (sum_nonneg fun j _ => hat x j) (sum_nonneg fun j _ => hbt x j)) (mem_univ c))
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun j _ => hbt c j)
  refine le_trans ?_ (single_le_sum (fun j _ => hat c j) h0)
  simp [c,middle_origin,Farey.moments]

#print axioms Grid.normalize
end
end FourSelmer.Arc.Farey
