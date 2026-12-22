import QMass
/-! One-dimensional discrete Fourier transform of the full interval
[-2P,2P]. The estimates hold before imposing a congruence. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section
variable {P D l R : ℕ} [NeZero l] [NeZero R] {β : ℝ} {a : ℤ}

def T (P : ℕ) (β : ℝ) := 1 + |β| *(P:ℝ)^2

structure Band (P D l : ℕ) (β : ℝ) : Prop where
  scale : 1 ≤ D
  fits : l ≤ P
  arc : |β| *l*P ≤ 1

def coeff (a : ℤ) (D : ℕ) : Prop := 1 ≤ a.natAbs ∧ a.natAbs ≤ D
def mesh (P D : ℕ) (β : ℝ) := D*T P β/P

def factor (P D : ℕ) (β : ℝ) := 512 * amp P (T P β) * D * L P

def wave (P : ℕ) (a : ℤ) (β θ : ℝ) :=
  pulse (β*a) θ (-(2*(P:ℝ))) (4*P+1)

lemma T_one (P : ℕ) (β : ℝ) : 1 ≤ T P β := le_add_of_nonneg_right (by positivity)
lemma T_pos (P : ℕ) (β : ℝ) : 0 < T P β := zero_lt_one.trans_le (T_one P β)

namespace Band
variable (g : Band P D l β)
include g
lemma pos : 0 < P := (NeZero.pos l).trans_le g.fits

omit [NeZero l] in
lemma short : (l:ℝ)*T P β ≤ 2*P := by
  have hl : (l:ℝ) ≤ P := by exact_mod_cast g.fits
  unfold T
  linarith [mul_le_mul_of_nonneg_right g.arc (Nat.cast_nonneg P)]

lemma small : mesh P D β * l ≤ 2*D := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast g.pos
  rw [mesh,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left g.short (Nat.cast_nonneg D)]

lemma sufficient (ha : coeff a D) :
    Envelope P (4*P+1) (-(2*(P:ℝ))) (β*a) (T P β) (mesh P D β) := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast g.pos
  obtain ⟨h1,h2⟩ := ha
  have ha' : 1 ≤ |(a:ℝ)| := by exact_mod_cast (show 1 ≤ |a| from by rw [←Int.natCast_natAbs]; exact_mod_cast h1)
  have ha'' : |(a:ℝ)| ≤ D := by exact_mod_cast (show |a| ≤ D from by rw [←Int.natCast_natAbs]; exact_mod_cast h2)
  have hb := g.pos
  refine ⟨hb,by rw [abs_neg,abs_of_nonneg (by positivity)],by omega,T_one _ _,?_,?_,?_⟩
  · rw [T,abs_mul]
    gcongr; exact le_mul_of_one_le_right (abs_nonneg _) ha'
  · rw [mesh,le_div_iff₀ hp,abs_mul,T]
    linarith [mul_le_mul_of_nonneg_left ha'' (by positivity : 0 ≤ |β| *(P:ℝ)^2),
      Nat.cast_nonneg (α:=ℝ) D]
  · rw [mesh,div_mul_cancel₀ _ hp.ne']
    exact le_mul_of_one_le_left (T_pos _ _).le (by exact_mod_cast g.scale)

lemma factor_nonneg : 0 ≤ factor P D β :=
  have hl := L_one g.pos
  have hL : 0 ≤ L P := by linarith
  have ha := amp_pos g.pos (T_pos P β)
  by unfold factor; positivity

end Band
#print axioms Band.sufficient
end
end FourSelmer.Arc
