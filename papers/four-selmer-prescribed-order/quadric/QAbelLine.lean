import QRectangle
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Summation by parts in one coordinate. Every restriction of a
C¹ weight to the grid is a linear combination of initial segments
with a total variation bound independent of the mesh. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Smooth
noncomputable section
variable {P : ℕ}

def site (P j : ℕ) := ((j:ℝ) - 2*P)/P

def sample (f : ℝ → ℂ) (P j : ℕ) : ℂ :=
  if j ≤ 4*P then f (site P j) else 0

def changeAt (f : ℝ → ℂ) (P j : ℕ) := sample f P j - sample f P (j+1)

def term (f : ℝ → ℂ) (P : ℕ) (x : ℤ) (j : ℕ) : ℂ :=
  if x ∈ initialBlock P (j+1) then changeAt f P j else 0

lemma site_in (h : 0 < P) (j : ℕ) (b : j ≤ 4*P) :
    site P j ∈ Set.Icc (-2:ℝ) 2 := by
  have hp : (0:ℝ) < P := by exact_mod_cast h
  have d : (j:ℝ) ≤ 4*P := by exact_mod_cast b
  rw [site,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

lemma expand (f : ℝ → ℂ) {x : ℤ} (hx : x ∈ Quad.interval P) :
    ∑ j ∈ range (4*P+1), term f P x j = f (x/P) := by
  simp only [Quad.interval,mem_Icc] at hx
  let k := (x+2*P).toNat
  have h : k ≤ 4*P := by unfold k;omega
  have a : (range (4*P+1)).filter (fun j => x ∈ initialBlock P (j+1)) =
      Ico k (4*P+1) := by
    ext j
    simp only [k,mem_filter,mem_range,initialBlock,mem_Ico]
    omega
  simp only [term,←sum_filter,a]
  have d : site P k = x/P := by
    have e : (k:ℤ) = x+2*P := by dsimp [k];omega
    rw [site,←Int.cast_natCast k,e]
    push_cast
    ring
  have t := Finset.sum_Ico_sub (sample f P) (show k ≤ 4*P+1 by omega)
  have b : sample f P (4*P+1) = 0 := ite_eq_right (by omega)
  have c : sample f P k = f (x/P) := (ite_eq_left h).trans (congrArg f d)
  unfold changeAt
  rw [sum_sub_distrib] at t ⊢
  rw [b,c] at t
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg t).trans (by simp))

lemma variation {f : ℝ → ℂ} (a : ContDiff ℝ 1 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 0 < P →
      ∑ j ∈ range (4*P+1), ‖changeAt f P j‖ ≤ C := by
  obtain ⟨K,b⟩ := a.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-2:ℝ) 2) isCompact_Icc
  refine ⟨4*K+‖f 2‖+1,by positivity,fun P h => ?_⟩
  have hp : (0:ℝ) < P := by exact_mod_cast h
  have e : site P (4*P) = 2 := by
    unfold site
    push_cast
    field_simp
    ring
  have top : changeAt f P (4*P) = f 2 := by simp [changeAt,sample,e]
  have small (j) (hj : j ∈ range (4*P)) : ‖changeAt f P j‖ ≤ (K:ℝ) * (P:ℝ)⁻¹ := by
    rw [mem_range] at hj
    have l := lipschitzOnWith_iff_dist_le_mul.mp b _ (site_in h j hj.le) _ (site_in h (j+1) hj)
    have d : site P j - site P (j+1) = - (P:ℝ)⁻¹ := by
      unfold site
      push_cast
      field_simp
      ring
    rw [dist_eq_norm,Real.dist_eq,d,abs_neg,abs_of_pos (by positivity)] at l
    simpa only [changeAt,sample,ite_eq_left hj.le,ite_eq_left (show j+1 ≤ 4*P from hj)] using l
  rw [sum_range_succ,top]
  refine (add_le_add_left (sum_le_sum small) _).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  have u : 4*(P:ℝ)*((K:ℝ)*(P:ℝ)⁻¹) = 4*K := by field_simp
  rw [u]
  linarith

#print axioms expand
#print axioms variation
end
end FourSelmer.Arc.Smooth
