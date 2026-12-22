import QArcSum
/-! Comparison of literal classes in the finite box. There are no
analytic hypotheses. The constant is independent of all coefficients. -/
open Finset Real FourSelmer.NormGrid FourSelmer.Replace
namespace FourSelmer.Arc.Expand
noncomputable section
open Farey
variable {G : Rect} {N R : ℕ} [NeZero R] {s t : Vec4 R}

def rectMass (G : Rect) (s : Vec4 R) := fiberMass G.T (fun _ => 1) (Quad.resid R) s

omit [NeZero R] in
lemma rect_mass_eq (G : Rect) (s : Vec4 R) :
    ∑ x ∈ G.T, address s x = (rectMass G s:ℂ) := by
  simp only [rectMass,fiberMass,address,sum_filter,Complex.ofReal_sum,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero]

def rectScale (ε : ℝ) (G : Rect) (R : ℕ) :=
  (G.D:ℝ)^6 * R * (G.P:ℝ) ^ (3/2+ε)

lemma absorb_arcs {ε : ℝ} {A : ℝ} (R N : ℕ)
    (ha : (G.P:ℝ) * L G.P^10 * (∑ l : Den G.P, Residue.rate l.val G.bad) ≤
      A * (G.P:ℝ) ^ (3/2+ε)) :
    4 * base G R * (N * L G.P) * (∑ q : Den G.P, Residue.rate q.val G.bad) ≤
      (N:ℝ)*G.P^2 * (4*C₀*A * rectScale ε G R) := by
  have hx : 0 < C₀ := by unfold C₀; positivity
  have he := mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ (N:ℝ) * G.P^2 * (4 * C₀ * G.D^6 * R))
  unfold base rectScale
  convert he using 1 <;> ring

omit [NeZero R] in
lemma normalized (G : Rect) (M : ℕ) (g : Grid G.P M) (s t : Vec4 R)
    (h : ∀ w : Pt → ℂ, sweep G.P M (signal G w) =
        (Farey.size G.P M:ℂ) * ∑ x ∈ G.T, w x) :
    (M:ℝ) * |rectMass G s - rectMass G t| ≤
      ‖sweep G.P M (signal G (address s)) - sweep G.P M (signal G (address t))‖ := by
  rw [h,h,rect_mass_eq,rect_mass_eq,←mul_sub,norm_mul,Complex.norm_natCast,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g.normalize) (abs_nonneg _)

theorem rectangles {ε : ℝ} (e : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ G : Rect, G.Size → ∀ R : ℕ, ∀ [NeZero R],
    G.reg R → ∀ s t : Vec4 R, G.good s → G.good t →
      |rectMass G s - rectMass G t| ≤ K * rectScale ε G R := by
  obtain ⟨A,hA,ha⟩ := Residue.average e
  have hx : 0 < C₀ := by unfold C₀; positivity
  refine ⟨4*C₀*A,by positivity,?_⟩
  intro G h R _ hr s t hs ht
  obtain ⟨N,hn,g,hg⟩ := exact_signal G (by have := h.big; omega)
  have he := (normalized G _ g s t hg).trans (all_arcs h hn hr hs ht)
  rw [Nat.cast_mul,Nat.cast_pow] at he
  have hp : 0 < G.P := by have := h.big; omega
  exact le_of_mul_le_mul_left (he.trans (absorb_arcs R N (ha G h))) (by positivity)

#print axioms rectangles
end
end FourSelmer.Arc.Expand
