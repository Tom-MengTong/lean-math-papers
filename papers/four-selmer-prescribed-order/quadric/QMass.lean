import QFreq
import QEnvelope
/-! L¹ estimates in the Poisson index for one coordinate. We truncate
the spacing estimate by the number of available frequencies. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section
variable {P n l R : ℕ} [NeZero l] [NeZero R] {T b r x : ℝ}
  (g : Envelope P n r b T x) (hl : l ≤ P) (v : ZMod R)

def weight (n : ℕ) (r b : ℝ) (v : ZMod R) (c : ZMod l) := ‖pulse b (freq v c) r n‖
def offZ (v : ZMod R) (l : ℕ) [NeZero l] :=
  univ.filter (fun c : ZMod l => freq v c ≠ 0)

include g hl
omit [NeZero R] in
theorem cap_mass (s : Finset (ZMod l)) {U : ℝ} (hu : 0 ≤ U)
    (h : x ≤ 1 → ∀ c ∈ s, weight n r b v c ≤ U) :
    ∑ c ∈ s, weight n r b v c ≤ 2*U + 204*amp P T*x*l*L P := by
  have hc : s.card ≤ l := (card_le_univ _).trans_eq (ZMod.card _)
  have hp := NeZero.pos l
  have hh := har_L (hl.trans (show P ≤ 5*P by omega)) g.large
  have h0 := g.xpos
  have h1 := g.amp_pos'
  have hL := L_one g.large
  have hL' : 0 ≤ L P := by linarith
  by_cases hx : x ≤ 1
  · have hspace := (freq_spacing (l:=l) v).sub (show s ⊆ univ from subset_univ _)
    refine (hspace.bound (δ:=1/l) (g:=weight n r b v) (V:=102*amp P T*x)
      (by positivity) hu (by positivity) hc ?_).trans ?_
    · intro c hc'
      refine ⟨norm_nonneg _,h hx c hc', (g.decay _).trans ?_⟩
      linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ amp P T*x by positivity)]
    · refine add_le_add le_rfl ?_
      rw [div_div_eq_mul_div,div_one]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  · have hx' := lt_of_not_ge hx
    calc
      _ ≤ ∑ _ ∈ s, 2*amp P T*x := sum_le_sum fun c _ =>
        (g.size _).trans (by linarith [mul_le_mul_of_nonneg_left hx'.le h1.le])
      _ = s.card*(2*amp P T*x) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ l*(2*amp P T*x) := by gcongr
      _ ≤ 204*amp P T*x*l := by linarith [show 0 ≤ amp P T*x*l by positivity]
      _ ≤ _ := le_add_of_nonneg_of_le (by positivity)
        (le_mul_of_one_le_right (by positivity) hL)

omit [NeZero R] in
theorem mass_all :
    ∑ c : ZMod l, weight n r b v c ≤ 4*amp P T + 204*amp P T*x*l*L P := by
  have h1 := g.amp_pos'
  rw [show (4:ℝ)*amp P T = 2*(2*amp P T) by ring]
  refine cap_mass g hl v _ (by positivity) (fun hx c _ => (g.size _).trans ?_)
  linarith [mul_le_mul_of_nonneg_left hx h1.le]

theorem mass_off :
    ∑ c ∈ offZ v l, weight n r b v c ≤ 408*amp P T*x*R*l*L P := by
  have h0 := g.xpos
  have h1 := g.amp_pos'
  have hR : 1 ≤ (R:ℝ) := by exact_mod_cast NeZero.pos R
  have hL := L_one g.large
  have hp := NeZero.pos l
  refine (cap_mass g hl v (offZ v l) (U:=102*amp P T*x*R*l) (by positivity) ?_).trans ?_
  · intro hx c hc
    have he := freq_nonzero v c (mem_filter.mp hc).2
    have hh := (mul_le_mul_of_nonneg_left he (norm_nonneg (pulse b (freq v c) r n))).trans
      (g.decay (freq v c))
    rw [mul_one_div,div_le_iff₀ (by positivity)] at hh
    unfold weight
    linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ amp P T*x*R*l by positivity)]
  · have a := le_mul_of_one_le_right (by positivity : 0 ≤ amp P T*x*R*l) hL
    have hh : 0 ≤ L P := by linarith
    have b' := le_mul_of_one_le_right (by positivity : 0 ≤ amp P T*x*l*L P) hR
    linarith

#print axioms mass_all
#print axioms mass_off
end
end FourSelmer.Arc
