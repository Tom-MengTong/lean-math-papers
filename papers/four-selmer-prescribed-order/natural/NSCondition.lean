import NSRatio

/-! A quantitative inference at fixed order from a comparison of the
first two pure ranks. No assumptions of independence between them. -/
open Real Finset FourSelmer.Flip
noncomputable section
namespace FourSelmer.Natural
local notation "q" => ((2:ℝ)⁻¹)

abbrev Measure := Set (ℕ × ℕ) → ℝ

structure Close (P : Measure) (e : ℝ) : Prop where
  pos : ∀ U, 0 ≤ P U
  mono : Monotone P
  near : ∀ U, |P U-plane U| ≤ e

def conditional (P : Measure) (m : ℕ) (S : Set ℕ) :=
  P (select m S) / P (select m Set.univ)

structure OrderLaw (P : Measure) (m : ℕ) (e : ℝ) : Prop where
  nonempty : 0 < P (select m Set.univ)
  estimate : ∀ S, |conditional P m S-predict m S| ≤ 16*risk m e
  endpoint : q^(m^2)/64 ≤ conditional P m {m} ∧ conditional P m {m} ≤ 17*q^(m^2)

variable {P : Measure} {e : ℝ} {m : ℕ}

theorem order_law (W : Close P e) (sm : risk m e ≤ q^(m^2)/1024) : OrderLaw P m e := by
  have b := W.near (select m Set.univ)
  rw [order_zero] at b
  have g (S : Set ℕ) : 0 < P (select m Set.univ) ∧
      |conditional P m S-predict m S| ≤ 16*risk m e := by
    have a := W.near (select m S)
    rw [order_plane] at a
    have t := change (W.pos (select m S))
      (W.mono (show select m S ⊆ select m Set.univ from fun _ h => ⟨h.1,Set.mem_univ _⟩))
      (small sm) b a
    rw [mul_div_mul_left _ _ (factor_pos m).ne'] at t
    exact ⟨t.1,t.2.trans (amplify _ ((abs_nonneg _).trans b))⟩
  refine ⟨(g Set.univ).1,fun S => (g S).2,?_⟩
  have c := abs_le.mp (g {m}).2
  have v := elementary m
  constructor <;> linarith [show 0 ≤ q^(m^2) by positivity]

theorem relative (W : Close P e) (sm : risk m e ≤ q^(m^2)/1024) :
    |conditional P m {m} / predict m {m}-1| ≤
      512 * (2:ℝ)^(m*(m-1)+m^2) * e := by
  have t := (order_law W sm).estimate {m}
  have l := (elementary m).1
  have v : 0 < predict m {m} := lt_of_lt_of_le (by positivity) l
  rw [div_sub_one v.ne',abs_div,abs_of_pos v]
  refine (div_le_div_of_nonneg_right t v.le).trans ?_
  have g := (abs_nonneg _).trans t
  refine (div_le_div_of_nonneg_left g (by positivity) l).trans_eq ?_
  rw [risk,inv_pow,pow_add];field_simp;ring

#print axioms order_law
#print axioms relative
end FourSelmer.Natural
