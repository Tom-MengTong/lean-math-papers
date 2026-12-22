import QWeighted

/-! Remove the box from the statement when the weight vanishes
outside the product of four copies of [-2,2]. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Smooth
open Expand Census
noncomputable section

def BoxSupport (w : Weight) : Prop :=
  ∀ x y z t : ℝ, (w.1.1 x * w.1.2 y) * (w.2.1 z * w.2.2 t) ≠ 0 →
    (x ∈ Set.Icc (-2:ℝ) 2 ∧ y ∈ Set.Icc (-2:ℝ) 2) ∧
    (z ∈ Set.Icc (-2:ℝ) 2 ∧ t ∈ Set.Icc (-2:ℝ) 2)

lemma member {P : ℕ} (hp : 0 < P) (x : ℤ) (hx : (x:ℝ)/P ∈ Set.Icc (-2:ℝ) 2) :
    x ∈ Quad.interval P := by
  have a : 0 < (P:ℝ) := by exact_mod_cast hp
  rw [Set.mem_Icc,le_div_iff₀ a,div_le_iff₀ a,neg_mul] at hx
  rw [Quad.interval,mem_Icc]
  exact_mod_cast hx

lemma short {w : Weight} (hs : BoxSupport w) {F : Form}
    (h : (whole F).Size) {x : Pt} (a : weight w F.P x ≠ 0) : x ∈ (whole F).cube := by
  have b : 2 ≤ F.P := h.big
  have t : 0 < F.P := by omega
  obtain ⟨⟨i,j⟩,k,l⟩ := hs (x.1.1/F.P) (x.1.2/F.P) (x.2.1/F.P) (x.2.2/F.P) a
  simp only [whole,full_box,Quad.cube,mem_product]
  exact ⟨⟨member t _ i,member t _ j⟩,member t _ k,member t _ l⟩

def addressSum (F : Form) (w : Weight) {R} (s : Vec4 R) : ℂ :=
  ∑' x : Pt, if (whole F).value x = F.b ∧ Quad.resid R x = s then weight w F.P x else 0

lemma truncate {w : Weight} (hs : BoxSupport w) {F : Form}
    (h : (whole F).Size) {R} (s : Vec4 R) : addressSum F w s = total F w s := by
  rw [addressSum,tsum_eq_sum (s:=((whole F).T.filter (fun x => Quad.resid R x = s))) (by
    intro x hx
    split
    · rename_i k
      by_contra g
      exact hx (mem_filter.mpr ⟨mem_filter.mpr ⟨short hs h g,k.1⟩,k.2⟩)
    · rfl)]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact ite_eq_left ⟨(mem_filter.mp a).2,b⟩

/-- The compatible-address estimate with a single complex main term.
We have saved a factor D in the error and D² in the main term. -/
theorem quadrics {w : Weight} (hw : Regular w) (hs : BoxSupport w) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ F : Form, (whole F).Size → ∀ R : ℕ, ∀ [NeZero R], (whole F).reg R →
      ∃ H₀ : ℂ, ‖H₀‖ ≤ C * ((F.P:ℝ)^2 * log (2*F.P) * (R.divisors.card:ℝ) / (R:ℝ)^3) ∧
      ∀ s : Vec4 R, (whole F).good s →
        ‖addressSum F w s - H₀‖ ≤ K * ((F.D:ℝ)^6 * R * (F.P:ℝ) ^ (3/2+ε)) := by
  obtain ⟨C,c,g⟩ := weighted hw
  refine ⟨C*7200,by positivity,fun ε e => ?_⟩
  obtain ⟨K,k,u⟩ := g ε e
  refine ⟨K,k,fun F v R _ r => ⟨mainTerm F w R,?_,fun s hs' => ?_⟩⟩
  · apply (u F v R r).1.trans_eq
    change C * (7200*(F.P:ℝ)^2 * log (2*F.P)*(R.divisors.card:ℝ)/(R:ℝ)^3) = _
    ring
  rw [truncate hs v s]
  exact (u F v R r).2 s hs'

#print axioms quadrics
end
end FourSelmer.Arc.Smooth
