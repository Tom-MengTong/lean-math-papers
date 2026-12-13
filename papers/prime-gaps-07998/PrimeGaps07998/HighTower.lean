import PrimeGaps07998.HighScales

/-! Instantiate the signed estimate without modifying the original dyadic ranges. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Free
open Real Grouping Strips

variable {L d s k c C Y : ℝ}

theorem crest (L d s k : ℝ) (hz : Y ≤ 2*exp L ^ 2) :
    Y*(4*tiny L d s k*p L k*p L (1+d-s)) ≤
      (16*p L α)*p L s ^ 2*p L (1+d-s) ^ 2/2 := by
  have hk := pos L k
  have hn := pos L (1+d-s)
  have ht := tpos L d s k
  refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans_eq ?_
  calc
    _ = 8*(exp L ^ 2*tiny L d s k*p L k*p L (1+d-s)) := by ring
    _ = 8*(p L α*(p L s ^ 2*p L (1+d-s) ^ 2)) := by
      rw [mass_eq,tiny,← pe L,ppow,pmul,pmul,pmul,pmul]
      congr 2
      push_cast
      ring
    _ = _ := by ring

theorem tower_ok (h : Slice L d s k) (h₀ : Basic L c) (hc : Law c C)
    (hf : s+0.02 < k+1-d) (hy : exp L ^ 2/2 ≤ Y) (hz : Y ≤ 2*exp L ^ 2) :
    Tower c C (p L (s/6)) (p L s) (16*p L α) (apex L d s) Y
      (p L (1+d-s)) (p L k) (baseR L d Y) (4*tiny L d s k*p L k*p L (1+d-s))
      (p L (1+d-s)/(p L k*tiny L d s k)) := by
  have hp : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hk := pos L k
  have hn := pos L (1+d-s)
  have ht := tpos L d s k
  obtain ⟨h₁,h₂,h₃⟩ := roomR h h₀ (baseR_bounds L d hy hz).1
  refine ⟨hc,zone_ok h h₀,h.nn,h.kn,by positivity,hp,vpos _ _ _,?_,crest L d s k hz,
    ?_,h₁,h₂,?_,h₃⟩
  · rw [baseR,mass_eq]
    field_simp
  · field_simp
  · exact le_trans (le_of_eq (by field_simp;ring)) (small_tiny h h₀ hf)

theorem logR (h : Slice L d s k) (hz : Y ≤ 2*exp L ^ 2) (hy : exp L ^ 2/2 ≤ Y) :
    1 + log (baseR L d Y) ≤ 2*L := by
  have hh := baseR_bounds L d hy hz
  have hh' := log_le_log (lt_of_lt_of_le (div_pos (pos _ _) (by norm_num)) hh.1) hh.2
  rw [plog] at hh'
  linarith only [hh',h.hl,mul_le_mul_of_nonneg_right (by linarith [h.hd.dhi] : 2*d ≤ 1) h.lp.le]

end PrimeGaps.Free
