import QUniform
import QDensity
import QVolume

/-! The common term is the exact average over compatible classes.
Its upper bound holds for every allowed modulus. -/
open Finset Real FourSelmer.NormGrid FourSelmer.Replace
namespace FourSelmer.Arc.Census
open Expand
noncomputable section
variable {R : ℕ} [NeZero R] {G : Rect}

lemma count_pos (h : G.reg R) : 0 < count G R := by
  have a := lt_of_lt_of_le (pow_pos (NeZero.pos R) 3) (lower h)
  exact Nat.pos_of_mul_pos_left a

omit [NeZero R] in
lemma reduction {x : Pt} (h : x ∈ G.T) :
    G.good (Quad.resid R x) := by
  have t := congrArg (fun z : ℤ => (z:ZMod R)) (mem_filter.mp h).2
  simpa only [Rect.good,Rect.value,Quad.resid,NormGrid.plane,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow] using t

lemma average_eq (G : Rect) (R : ℕ) [NeZero R] :
    ∑ s ∈ points G R, rectMass G s = G.T.card := by
  have k : ∀ x ∈ G.T, Quad.resid R x ∈ points G R :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _,reduction hx⟩
  simpa only [rectMass,fiberMass,sum_const,nsmul_eq_mul,mul_one] using
    (sum_fiberwise_of_maps_to (g:=Quad.resid R) k (fun _ => (1:ℝ)))

def mean (G : Rect) (R : ℕ) [NeZero R] : ℝ := (G.T.card:ℝ)/count G R

def major (G : Rect) (R : ℕ) : ℝ :=
  7200 * G.P^2 * log (2*G.P) * (R.divisors.card:ℝ) / (R:ℝ)^3

lemma small (s : G.Size) (h : G.reg R) : |mean G R| ≤ major G R := by
  have c : (0:ℝ) < count G R := by exact_mod_cast count_pos h
  have r : (0:ℝ) < R := by exact_mod_cast NeZero.pos R
  have d : (R:ℝ)^3 ≤ R.divisors.card * (count G R:ℝ) := by exact_mod_cast lower h
  rw [mean,abs_of_nonneg (by positivity),major,div_le_div_iff₀ c (by positivity)]
  rw [mul_assoc]
  exact mul_le_mul (Box.general_points G s) d (by positivity)
    ((Nat.cast_nonneg _).trans (Box.general_points G s))

lemma compare {s : Vec4 R} {d : ℝ} (h : G.reg R)
    (u : ∀ t : Vec4 R, G.good t → |rectMass G s - rectMass G t| ≤ d) :
    |rectMass G s - mean G R| ≤ d := by
  have c : (0:ℝ) < count G R := by exact_mod_cast count_pos h
  have f (t) (ht : t ∈ points G R) := u t (mem_filter.mp ht).2
  have b := (abs_sum_le_sum_abs (fun t => rectMass G s - rectMass G t) (points G R)).trans
    (sum_le_sum f)
  rw [sum_sub_distrib,average_eq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at b
  rw [←mul_le_mul_iff_right₀ c,←abs_of_pos c,←abs_mul,abs_of_pos c,mean,mul_sub,mul_div_cancel₀ _ c.ne']
  exact b

theorem bound_rectangles {ε : ℝ} (e : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ G : Rect, G.Size → ∀ R : ℕ, ∀ [NeZero R], G.reg R →
      |mean G R| ≤ major G R ∧ ∀ s : Vec4 R, G.good s →
        |rectMass G s - mean G R| ≤ K * rectScale ε G R := by
  obtain ⟨K,k,b⟩ := rectangles e
  exact ⟨K,k,fun G w R _ h => ⟨small w h,fun s g => compare h (fun t => b G w R h s t g)⟩⟩

#print axioms bound_rectangles
end
end FourSelmer.Arc.Census
