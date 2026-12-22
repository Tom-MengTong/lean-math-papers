import NormWords

/-! Literal weighted fiber counts on the four-variable norm equation.
Only a common main term on compatible classes is needed. At modulus
one a size bound for this term will control total mass. -/
open Finset Real FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section

abbrev Pt := (ℤ × ℤ) × (ℤ × ℤ)
def normZ (A : ℤ) (x : ℤ × ℤ) := x.1^2-A*x.2^2
lemma N_plane (A : ℤ) (R : ℕ) (x : ℤ × ℤ) :
    N A (plane R x) = (normZ A x : ZMod R) := by
  simp [N,plane,normZ]

structure Quad where
  A : ℤ
  B : ℤ
  c : ℤ
  d : ℤ
  b : ℤ
  P : ℕ
  D : ℕ

namespace Quad
variable (F : Quad)
def value (x : Pt) := F.c * normZ F.A x.1 + F.d * normZ F.B x.2
def interval (P : ℕ) := Icc (-(2*P):ℤ) (2*P)
def cube (P : ℕ) :=
  let I := interval P
  (I ×ˢ I) ×ˢ (I ×ˢ I)
def T := (cube F.P).filter (fun x => F.value x = F.b)
def bad := (2*F.b*F.c*(-F.A*F.c)*F.d*(-F.B*F.d)).natAbs
def reg (R : ℕ) := Squarefree R ∧ R.Coprime F.bad
def resid (R : ℕ) (x : Pt) := (plane R x.1,plane R x.2)
def good {R : ℕ} (u : Plane R × Plane R) : Prop :=
  F.c * N F.A u.1 + F.d * N F.B u.2 = (F.b : ZMod R)
instance {R : ℕ} (u : Plane R × Plane R) : Decidable (F.good u) := by
  unfold good
  infer_instance

lemma good_at {x : Pt} (hx : x ∈ F.T) (R : ℕ) : F.good (resid R x) := by
  have hh := (mem_filter.mp hx).2
  change F.value x = F.b at hh
  unfold good resid
  simp only [N_plane,←hh,value,Int.cast_add,Int.cast_mul]

def err (K : ℝ) (R : ℕ) := K * F.D^7 * (R:ℝ) * (F.P:ℝ)^(151/100:ℝ)
def main (K : ℝ) := K * F.D^2 * F.P^2 * log (2*F.P)
def target (K : ℝ) (X : ℝ) := K * F.D^7 * (F.P:ℝ)^(151/100:ℝ) * X^(4/125:ℝ)

structure Size : Prop where
  big : 2 ≤ F.P
  fit : F.D ≤ F.P
  c : 1 ≤ F.c.natAbs ∧ F.c.natAbs ≤ F.D
  d : 1 ≤ F.d.natAbs ∧ F.d.natAbs ≤ F.D
  a : 1 ≤ (F.A*F.c).natAbs ∧ (F.A*F.c).natAbs ≤ F.D
  b : 1 ≤ (F.B*F.d).natAbs ∧ (F.B*F.d).natAbs ≤ F.D
  rhs : 0 < F.b.natAbs ∧ F.b.natAbs ≤ F.P^4

/-- The portion of the weighted circle-method estimate needed here.
The bound on H is used only for R = 1. -/
def Common (w : Pt → ℝ) (K : ℝ) : Prop :=
  ∀ R : ℕ, ∀ [NeZero R], F.reg R → ∃ H : ℝ,
    (R = 1 → |H| ≤ F.main K) ∧
    ∀ u, F.good u → |fiberMass F.T w (resid R) u - H| ≤ F.err K R

variable {F} {w : Pt → ℝ} {K X : ℝ} {R : ℕ} [NeZero R]

lemma Common.mass (L : F.Common w K) :
    ∑ x ∈ F.T, w x ≤ F.main K + F.err K 1 := by
  obtain ⟨H,hH,he⟩ := L 1 ⟨squarefree_one,Nat.coprime_one_left _⟩
  let u : Plane 1 × Plane 1 := ((0,0),(0,0))
  have hg : F.good u := Subsingleton.elim _ _
  have hf : fiberMass F.T w (resid 1) u = ∑ x ∈ F.T, w x := by
    rw [fiberMass,filter_true_of_mem (by intro x _; exact Subsingleton.elim _ _)]
  have hh := he u hg
  rw [hf] at hh
  linarith [(le_abs_self H).trans (hH rfl),(le_abs_self _).trans hh]

def pred (F : Quad) (H : ℝ) (u : Plane R × Plane R) := if F.good u then H else 0

theorem Common.table (L : F.Common w K) (hK : 0 ≤ K) (hr : F.reg R)
    (hx : 0 ≤ X) (hl : (R:ℝ) ≤ X^(4/625:ℝ)) :
    ∃ H, ∑ u, |fiberMass F.T w (resid R) u - F.pred H u| ≤ F.target K X := by
  obtain ⟨H,_,he⟩ := L R hr
  refine ⟨H,(sum_le_sum (g:=fun _ => F.err K R) (fun u _ => ?_)).trans ?_⟩
  · by_cases hg : F.good u
    · rw [pred,ite_eq_left hg]; exact he u hg
    have hz : fiberMass F.T w (resid R) u = 0 := by
      apply sum_eq_zero
      intro x hx
      obtain ⟨hxT,rfl⟩ := mem_filter.mp hx
      exact (hg (F.good_at hxT R)).elim
    rw [hz,pred,ite_eq_right hg,sub_zero,abs_zero]
    unfold err; positivity
  · have hp := pow_le_pow_left₀ (Nat.cast_nonneg R) hl 5
    rw [←rpow_mul_natCast hx] at hp
    norm_num at hp
    simp only [sum_const,card_univ,Plane,Fintype.card_prod,ZMod.card,nsmul_eq_mul,
      Nat.cast_mul,err,target]
    calc
      _ = K * F.D^7 * (F.P:ℝ)^(151/100:ℝ) * (R:ℝ)^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

#print axioms Common.mass
#print axioms Common.table
end Quad
end
end FourSelmer.NormGrid
