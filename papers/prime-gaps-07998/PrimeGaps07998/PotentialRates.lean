import PrimeGaps07998.PotentialJoin

/-! Upper and lower Rosser kernels and the inequalities along every step of
the exact product mesh. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Envelope
variable {a b t : ℝ}

def U (s : ℝ) := if s < cutoff then (1:ℝ) else B (s-1)/(s-1)
def D (s : ℝ) := A (s-1)/(s-1)

theorem B₂ (h : t ≤ 3) : B t = B2 (3-t) := by
  rcases h.eq_or_lt with rfl|ht
  · norm_num [B,piece,B2,B3]
  · simp [B,piece,ht]

theorem B₃ (h : 3 ≤ t) (ht : t ≤ 4) : B t = B3 (4-t) := by
  rcases ht.eq_or_lt with rfl|ht
  · norm_num [B,piece,B3,B4]
  · simp [B,piece,not_lt.mpr h,ht]

theorem A₃ (h : 3 ≤ t) (ht : t ≤ 4) : A t = A3 (4-t) := by
  rcases ht.eq_or_lt with rfl|ht
  · norm_num [A,piece,A3,A4]
  · simp [A,piece,not_lt.mpr h,ht]

theorem B₄ (h : 4 ≤ t) (ht : t ≤ 5) : B t = B4 (5-t) := by
  rcases ht.eq_or_lt with rfl|ht
  · norm_num [B,piece,B4,T]
  · simp [B,piece,not_lt.mpr h,ht,show ¬t<3 by linarith]

theorem A₄ (h : 4 ≤ t) (ht : t ≤ 5) : A t = A4 (5-t) := by
  rcases ht.eq_or_lt with rfl|ht
  · norm_num [A,piece,A4,T]
  · simp [A,piece,not_lt.mpr h,ht,show ¬t<3 by linarith]

theorem U_one (b : ℝ) : U b ≤ 1 := by
  unfold U
  split
  · exact le_rfl
  · rename_i h
    have hb := le_of_not_gt h
    have hc : 2 ≤ cutoff-1 := by norm_num [cutoff]
    rw [div_le_iff₀ (by linarith : 0 < b-1),one_mul]
    refine (B_anti hc (by linarith)).trans ?_
    rw [B₂ (by norm_num [cutoff])]
    exact near_cut.trans (by linarith)

theorem U_anti (hab : a ≤ b) : U b ≤ U a := by
  by_cases h : a < cutoff
  · simpa only [U,ite_eq_left h] using U_one b
  · have ha : 2 ≤ a-1 := by unfold cutoff at h; linarith
    rw [U,U,ite_eq_right h,ite_eq_right (by linarith : ¬b<cutoff)]
    exact div_le_div₀ (B_nn _) (B_anti ha (by linarith)) (by linarith) (by linarith)

theorem D_anti (ha : 2 ≤ a) (hab : a ≤ b) : D b ≤ D a := by
  exact div_le_div₀ (A_nn _) (A_anti (by linarith : 0 ≤ a-1) (by linarith : a-1 ≤ b-1))
    (by linarith) (by linarith)

theorem tail_U (ht : 5 ≤ t) : U t ≤ sT t := by
  rw [U,ite_eq_right (by unfold cutoff; linarith : ¬ t<cutoff),
    div_le_iff₀ (by linarith : 0 < t-1),mul_comm]
  rcases le_total t 6 with h|h
  · rw [B₄ (by linarith) (by linarith),sT,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have e := B4_tail (by linarith : 0 ≤ 6-t) (by linarith)
    rwa [show 6-(6-t)=t by ring,show 5-(6-t)=t-1 by ring,
      show 6-t=5-(t-1) by ring] at e
  · rw [B,piece,ite_eq_right (by linarith : ¬t-1<3),piece,
      ite_eq_right (by linarith : ¬t-1<4),piece,ite_eq_right (by linarith : ¬t-1<5)]
    exact T_tail h

theorem tail_D (ht : 5 ≤ t) : D t ≤ sT t := by
  rw [D,div_le_iff₀ (by linarith : 0 < t-1),mul_comm]
  rcases le_total t 6 with h|h
  · rw [A₄ (by linarith) (by linarith),sT,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have e := A4_tail (by linarith : 0 ≤ 6-t) (by linarith)
    rwa [show 6-(6-t)=t by ring,show 5-(6-t)=t-1 by ring,
      show 6-t=5-(t-1) by ring] at e
  · rw [A,piece,ite_eq_right (by linarith : ¬t-1<3),piece,
      ite_eq_right (by linarith : ¬t-1<4),piece,ite_eq_right (by linarith : ¬t-1<5)]
    exact T_tail h

theorem A_step (ha : 0 ≤ a) (hab : a ≤ b) : (b-a)*U b ≤ A a-A b := by
  refine rate_A (b:=b) (U_one b) ?_ ?_ (fun _ ht he => (U_anti he).trans (tail_U ht))
    a b ha hab le_rfl
  · intro t h₁ h₂ he
    refine (U_anti he).trans ?_
    rw [U]
    split
    · exact near_slope (by linarith)
    · rw [div_le_iff₀ (by linarith : 0 < t-1),B₂ (by linarith),mul_comm]
      have h := sA3_bound (by linarith : 0 ≤ 4-t) (by linarith)
      rw [show 3-(4-t)=t-1 by ring] at h
      rwa [show 3-(t-1)=4-t by ring]
  · intro t h₁ h₂ he
    refine (U_anti he).trans ?_
    rw [U,ite_eq_right (by unfold cutoff; linarith : ¬ t<cutoff),
      div_le_iff₀ (by linarith : 0 < t-1),B₃ (by linarith) (by linarith),mul_comm]
    have h := sA4_bound (by linarith : 0 ≤ 5-t) (by linarith)
    rw [show 4-(5-t)=t-1 by ring] at h
    rwa [show 4-(t-1)=5-t by ring]

theorem B_step (ha : 2 ≤ a) (hab : a ≤ b) : (b-a)*D b ≤ B a-B b := by
  refine rate_B (b:=b) (w:=D b) ?_ ?_ ?_
    (fun _ ht he => (D_anti (by linarith) he).trans (tail_D ht)) a b ha hab le_rfl
  · intro t h₁ h₂ he
    refine (D_anti h₁ he).trans ?_
    rw [D,div_le_iff₀ (by linarith : 0 < t-1),mul_comm]
    refine (A_small (by linarith : t-1 ≤ 3)).trans ?_
    have h := sB2_bound (by linarith : 0 ≤ 3-t) (by linarith)
    rwa [show 2-(3-t)=t-1 by ring] at h
  · intro t h₁ h₂ he
    refine (D_anti (by linarith) he).trans ?_
    rw [D,div_le_iff₀ (by linarith : 0 < t-1),mul_comm]
    refine (A_small (by linarith : t-1 ≤ 3)).trans ?_
    have h := sB3_bound (by linarith : 0 ≤ 4-t) (by linarith)
    rwa [show 3-(4-t)=t-1 by ring] at h
  · intro t h₁ h₂ he
    refine (D_anti (by linarith) he).trans ?_
    rw [D,div_le_iff₀ (by linarith : 0 < t-1),A₃ (by linarith) (by linarith),mul_comm]
    have h := sB4_bound (by linarith : 0 ≤ 5-t) (by linarith)
    rw [show 4-(5-t)=t-1 by ring] at h
    rwa [show 4-(t-1)=5-t by ring]

end PrimeGaps.Envelope
