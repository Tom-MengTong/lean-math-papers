import PrimeGaps07998.OrbitSum
import PrimeGaps07998.StripWeight

/-! The short direction estimate summed over an entire determinant
strip, with an arbitrary weight of controlled relative variation. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Lines Finset Osc Real

structure Law (c C : ℝ) : Prop where
  cp : 0 < c
  cu : c ≤ 1
  pos : 0 < C
  line : ∀ {s : Line} {T K N D j i S : ℝ} {t : ℤ} {f : ℝ → ℂ},
    s.Block T K N D j i 1 → 4*D/(K*N) ≤ c → 1 ≤ T → 1 ≤ S → 0 < s.C →
    s.center N D = S^6 → 0 ≤ t → (∀ y ∈ Set.Icc 0 (t:ℝ), s.Piece N D y) → Line.Weight f →
    ‖∑ k ∈ Icc (0:ℤ) t, f (s.ratio k) * e (s.phase k)‖ ≤ C*T*(S/√T+1/S)

theorem law : ∃ c C : ℝ, Law c C := by
  obtain ⟨c,C,hc,hc',hC,H⟩ := Line.weighted_short_segment 1 le_rfl
  refine ⟨c,1202*C,hc,hc',by positivity,?_⟩
  intro s T K N D j i S t f h he ht hs hC' hS h₀ hp hf
  have hh := H s T K N D j i 1 S 0 t (fun k => f (s.ratio k)) s.phase h he ht hs hC'
    (by simp [hS]) (by simpa using hp) (.inl rfl)
  have hw := h.variation (he.trans hc') h₀ hp hf
  have ht' := h.hT
  have hs' : 0 < S := by linarith
  exact hh.trans ((mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ C*T*(S/√T+1/S))).trans_eq
    (by ring))

variable {c C N K D j i V S F : ℝ} {a b : ℕ}

theorem Law.strip_sum (h : Law c C) (g : Data N K D j i)
    (ha : N ≤ a) (hb : (b:ℝ) ≤ 2*N) (hc : 4*D/(K*N) ≤ c)
    (hv : 0 < V) (ht : 2*V^2 ≤ √(N*D/K)) (hs : 1 ≤ S) (hf : 0 < F)
    (he : F*√(D/(N*N)) = S^6) {f : ℝ → ℂ} (hw : Line.Weight f) :
    ‖∑ p ∈ strip j i D a b, f (quotient j i p)*e (F*√(quotient j i p))‖ ≤
      C*(S/V+1/S)*(9*N*D/K) := by
  obtain ⟨d⟩ := g.direction
  have hp := h.pos
  have hs' : 0 < S := by linarith
  refine d.combine ha hb F (fun x => f x*e (F*√x)) (by positivity) ?_
  intro s t H hF h₀ hu
  have hh := h.line H hc d.length hs (by rw [hF];exact hf)
    (by rw [Line.center,hF,he]) h₀ hu hw
  simp only [Line.phase,hF] at hh
  have ht' := d.tp
  have hle : V ≤ √d.T := by rw [le_sqrt hv.le ht'.le];linarith [d.long]
  rw [mul_right_comm C] -- move the actual length next to C
  exact hh.trans (by gcongr)

theorem Data.size (g : Data N K D j i) (ha : N ≤ a) (hb : (b:ℝ) ≤ 2*N) :
    ((strip j i D a b).card:ℝ) ≤ 18*N*D/K := by
  obtain ⟨d⟩ := g.direction
  have hh := d.combine ha hb 1 (fun _ => 1) (show (0:ℝ) ≤ 2 by norm_num) (by
    intro s t h _ ht hp
    have hn : 0 ≤ (t:ℝ) := by exact_mod_cast ht
    have hw := h.width (hp _ (Set.left_mem_Icc.mpr hn)) (hp _ (Set.right_mem_Icc.mpr hn))
    rw [sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast,Int.card_Icc,sub_zero,
      ← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [d.length])
  rw [sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast] at hh
  exact hh.trans_eq (by ring)
end PrimeGaps.Strips
