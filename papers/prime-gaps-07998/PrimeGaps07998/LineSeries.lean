import PrimeGaps07998.LineBand

/-! Geometric summation of all levels, terminating before the uniform
small-level count. There is no logarithmic factor in the line bound. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Lines.Line
open Osc

variable {s : Line} {T B S C c p l u : ℝ} {a b : ℤ}

def below (s : Line) (T u : ℝ) (a b : ℤ) :=
  (Finset.Icc a b).filter fun z : ℤ => |s.coeff T z| ≤ u

def subsum (s : Line) (T u : ℝ) (a b : ℤ) :=
  ∑ z ∈ s.below T u a b, e (s.phase z)

theorem subsum_split (s : Line) (T : ℝ) (a b : ℤ) (h : l ≤ u) :
    s.subsum T u a b = s.subsum T l a b + ∑ z ∈ s.band T l u a b, e (s.phase z) := by
  have e1 : ((s.below T u a b).filter (fun z : ℤ => |s.coeff T z| ≤ l)) =
      s.below T l a b := by
    ext z
    simp only [below,Finset.mem_filter]
    exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q => ⟨⟨q.1,q.2.trans h⟩,q.2⟩⟩
  have e2 : ((s.below T u a b).filter (fun z : ℤ => ¬ |s.coeff T z| ≤ l)) =
      s.band T l u a b := by
    ext z
    simp only [below,band,Finset.mem_filter,not_le,Set.mem_Ioc]
    tauto
  rw [subsum,subsum,← e1,← e2,Finset.sum_filter_add_sum_filter_not]

theorem Region.base_case (h : s.Region T B S C c a b)
    (hp : 0 < p) (hpp : p ≤ 1) (hps : p^4*S^2 ≤ 1) :
    ‖s.subsum T (c*p^4) a b‖ ≤ 19*(2*B+1) := by
  have hc := h.lower
  have hb := h.large
  have hle := mul_le_of_le_one_right hc.le (pow_le_one₀ hp.le hpp (n:=4))
  have he := sublevel_count h.pos hc h.transverse (by positivity) hle h.good
    (s.below T (c*p^4) a b) (by
      intro z hz
      obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hz
      exact ⟨⟨Int.cast_le.mpr h₁,Int.cast_le.mpr h₂⟩,hz'⟩)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e,Finset.sum_const,nsmul_eq_mul,mul_one]
  refine he.trans ?_
  rw [h.scale]
  have hw : 2*(c*p^4)*(B*S^2)/c ≤ 2*B := by
    field_simp
    linarith
  gcongr

theorem Region.sum_below (h : s.Region T B S C c a b) (n : ℕ)
    (hp : 0 < p) (hpp : p ≤ 1) (hn : p^4*S^2 < n) :
    ‖s.subsum T (c*p^4) a b‖ ≤ 722*p*bill C B S + 19*(2*B+1) := by
  have hc := h.lower
  have hb := h.large
  have hs := h.size
  have hc' := h.bound
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact (not_lt_of_ge (by positivity) hn).elim
  | succ n ih =>
    by_cases hl : 1 ≤ p^4*S^2
    · have he : 0 < (n:ℝ) := by push_cast at hn;linarith
      have he' : 1 ≤ (n:ℝ) := by exact_mod_cast
        (show 1 ≤ n from (Nat.cast_pos.mp he))
      have hi : (p/2)^4*S^2 < n := by push_cast at hn;linarith
      have hp' : 0 < p/2 := by positivity
      have hpp' : p/2 ≤ 1 := by linarith
      have hstep := ih hp' hpp' hi
      have d : Layer S C c p (c*(p/2)^4) (c*p^4) :=
        ⟨hp,hpp,hl,le_rfl,mul_le_of_le_one_right hc.le (pow_le_one₀ hp'.le hpp'),Or.inl le_rfl⟩
      rw [s.subsum_split T a b (show c*(p/2)^4 ≤ c*p^4 by gcongr;linarith)]
      exact (norm_add_le _ _).trans ((add_le_add hstep (h.band_bound d)).trans_eq (by ring))
    · refine (h.base_case hp hpp (le_of_not_ge hl)).trans (le_add_of_nonneg_left ?_)
      unfold bill budget
      positivity

theorem Region.full (h : s.Region T B S C c a b) :
    ‖segment (sample s.phase) a b‖ ≤ 1083 * bill C B S + 19*(2*B+1) := by
  have he : s.below T C a b = Finset.Icc a b := by
    ext z
    rw [below,Finset.mem_filter,and_iff_left_iff_imp]
    intro hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hz
    exact h.coeff _ ⟨Int.cast_le.mpr h₁,Int.cast_le.mpr h₂⟩
  have hs : segment (sample s.phase) a b = s.subsum T C a b := by
    rw [subsum,he];rfl
  have dc : Layer S C c 1 c C :=
    ⟨zero_lt_one,le_rfl,by simpa using one_le_pow₀ h.size (n:=2),
      mul_le_of_le_one_right h.lower.le (by norm_num),le_rfl,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((1:ℝ)^4*S^2)
  have h1 := h.sum_below n zero_lt_one le_rfl hn
  rw [one_pow,mul_one] at h1
  rw [hs,s.subsum_split T a b (h.upper.trans h.bound)]
  exact (norm_add_le _ _).trans ((add_le_add h1 (h.band_bound dc)).trans_eq (by ring))

end PrimeGaps.Lines.Line
