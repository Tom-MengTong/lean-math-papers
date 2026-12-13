import PrimeGaps07998.ThirdScale

/-! One closed, constant-sign piece. If b is the last lattice point we
apply the shifted estimate only through b-1 and pay the term at b. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Real Finset

variable {B S C p : ℝ}

theorem budget_pos (hb : 0 < B) (hs : 0 < S) : 0 < budget B S := by
  unfold budget
  positivity

theorem budget_point (hb : 2 ≤ B) (hs : 0 < S) (hc : 1 ≤ C)
    (hp : 0 < p) (hpp : p ≤ 1) (hps : 1 ≤ p^4*S^2) :
    1 ≤ C^3*p*budget B S := by
  have hb' : 1 ≤ √B := Real.one_le_sqrt.mpr (by linarith)
  have hb'' : 0 < B := by linarith
  have he : p^4 ≤ p := pow_le_of_le_one hp.le hpp (by decide)
  have h : S^2 ≤ budget B S := by
    unfold budget
    exact (le_mul_of_one_le_left (by positivity) hb').trans (le_add_of_nonneg_right (by positivity))
  refine hps.trans (mul_le_mul (he.trans (le_mul_of_one_le_left hp.le (one_le_pow₀ hc))) h
    (by positivity) (by positivity))

def smallSlope (B C p : ℝ) := p^4/(C^2*B^3)
def largeSlope (B C p : ℝ) := C^2*p^4/B^3

theorem closed_third {a b : ℤ} {F g q : ℝ → ℝ} (hab : a ≤ b)
    (hb : 2 ≤ B) (hs : 0 < S) (hc : 1 ≤ C) (hp : 0 < p) (hpp : p ≤ 1)
    (hps : 1 ≤ p^4*S^2) (hlen : (b:ℝ)-a ≤ C*p^4*(B*S^2))
    (hF : Along F g a b) (hg : Along g q a b)
    (hq : Slopes q a b (smallSlope B C p) (largeSlope B C p)) :
    ‖segment (sample F) a b‖ ≤ 33*C^3*p*budget B S := by
  have hb' : 0 < B := by linarith
  have hc' : 0 < C := by linarith
  have hbp := budget_pos hb' hs
  have hpt := budget_point hb hs hc hp hpp hps
  rcases hab.eq_or_lt with rfl|hlt
  · simp only [segment,Icc_self,sum_singleton,norm_e]
    linarith
  let H := ⌊B⌋₊
  have hu : (H:ℝ) ≤ B := Nat.floor_le hb'.le
  have hh : B/2 ≤ (H:ℝ) := by unfold H; linarith [Nat.lt_floor_add_one B]
  have hH : 0 < H := by exact_mod_cast (show 0 < (H:ℝ) by linarith)
  have he : ((b-1:ℤ):ℝ)+1 = b := by simp
  have hl : 0 < smallSlope B C p := by unfold smallSlope; positivity
  have hsu : smallSlope B C p ≤ largeSlope B C p := by
    obtain ⟨_,_,h1,h2⟩ := hq a ⟨le_rfl,Int.cast_le.mpr hlt.le⟩
    exact h1.trans h2
  have h' := derivative_third (a:=a) (b:=b-1) (by omega) hl hsu (F:=F) (g:=g)
    (q:=q) (by rwa [he]) (by rwa [he]) (by rwa [he]) hH
  rw [show ((b-1:ℤ):ℝ)-a+1 = (b:ℝ)-a by push_cast;ring] at h'
  have hh' := le_of_sq_le_sq
    (h'.trans (outer_cost hb' hs hc hp hpp hps (by exact sub_nonneg.mpr (Int.cast_le.mpr hlt.le))
      hlen hh hu)) (by positivity)
  have hfin : segment (sample F) a b = segment (sample F) a (b-1) + e (sample F b) := by
    unfold segment
    rw [← sum_erase_add _ _ (mem_Icc.mpr ⟨hlt.le,le_refl b⟩),Icc_erase_right]
    rw [show Ico a b = Icc a (b-1) by ext i; simp only [mem_Ico,mem_Icc]; omega]
  rw [hfin]
  refine (norm_add_le _ _).trans ?_
  rw [norm_e]
  linarith only [hpt,hh']

theorem closed_third_signed {a b : ℤ} {F g q : ℝ → ℝ} (hab : a ≤ b)
    (hb : 2 ≤ B) (hs : 0 < S) (hc : 1 ≤ C) (hp : 0 < p) (hpp : p ≤ 1)
    (hps : 1 ≤ p^4*S^2) (hlen : (b:ℝ)-a ≤ C*p^4*(B*S^2))
    (hF : Along F g a b) (hg : Along g q a b)
    (hq : Slopes q a b (smallSlope B C p) (largeSlope B C p) ∨
          Slopes (-q) a b (smallSlope B C p) (largeSlope B C p)) :
    ‖segment (sample F) a b‖ ≤ 33*C^3*p*budget B S := by
  rcases hq with h|h
  · exact closed_third hab hb hs hc hp hpp hps hlen hF hg h
  · rw [← segment_opposite]
    exact closed_third hab hb hs hc hp hpp hps hlen (g:=-g)
      (fun x hx => (hF x hx).neg) (fun x hx => (hg x hx).neg) h

end PrimeGaps.Osc
