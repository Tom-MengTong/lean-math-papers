import PrimeGaps07998.GridsVE

/-! Actual prefixes of ARITHMETIC (1). The final bilinear form only sees
indices from 1 through ⌊M^β⌋. An atom below is determined on those indices,
including the index 1. No assumption is imposed on its other coordinates. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Mesh

inductive Tag (L : ℝ) : ℝ → Finset ℕ → Prop
  | old {t y : ℝ} (hy : 0 ≤ y) (ht : c+y ≤ t) (hl : t ≤ β) :
      Tag L t (rangeV L y)
  | wideRow {t y : ℝ} (hy : 3/100 ≤ y) (hu : y ≤ 17/100) (ht : c+y ≤ t) (hl : t ≤ β) :
      Tag L t (rangeV L (wide y))
  | shell : Tag L β (shellSet (cutoff L H) L)

def pref (L t : ℝ) (K : Finset ℕ) : Column :=
  fun d => if d ≤ cutoff L t then whole K L d else 0

def Atom (L : ℝ) (f : Column) :=
  ∃ (t : ℝ) (K : Finset ℕ), Tag L t K ∧
    ∀ d ∈ Icc 1 (cutoff L β), f d = pref L t K d

theorem atom_pref {L t : ℝ} {K : Finset ℕ} (h : Tag L t K) :
    Atom L (pref L t K) := ⟨t,K,h,fun _ _ => rfl⟩

theorem atom_whole {L : ℝ} {K : Finset ℕ} (h : Tag L β K) :
    Atom L (whole K L) := by
  refine ⟨β,K,h,fun d hd => ?_⟩
  simp [pref,(mem_Icc.mp hd).2]

theorem cell_sub {L y z : ℝ} (hl : 0 < L) (hyz : y ≤ z) (K : Finset ℕ) :
    cell L y z K = pref L (c+z) K - pref L (c+y) K := by
  have hn := cutoff_mono hl.le (show c+y ≤ c+z by linarith)
  funext n
  simp only [cell,band,mem_Ioc,pref,Pi.sub_apply]
  split_ifs <;> first | omega | simp_all

theorem pref_E {L y : ℝ} (hl : 0 < L) (hy : 0 ≤ y) (t : ℝ) :
    pref L t (rangeE L y) = pref L t (rangeV L (wide y)) - pref L t (rangeV L y) := by
  funext n
  simp only [pref,whole_E hl hy,Pi.sub_apply]
  split <;> simp

/-- Operator form of an ℓ¹ budget for a linear combination of prefixes. -/
def Span (L R : ℝ) (f : Column) : Prop :=
  ∀ T : Column →ₗ[ℝ] ℝ, ∀ X : ℝ, 0 ≤ X →
    (∀ g : Column, Atom L g → |T g| ≤ X) → |T f| ≤ R*X

namespace Span
variable {L R S : ℝ} {f g : Column}

theorem atom (h : Atom L f) : Span L 1 f := by
  intro T X _ hc
  simpa using hc f h

theorem add (hf : Span L R f) (hg : Span L S g) : Span L (R+S) (f+g) := by
  intro T X hX hc
  rw [map_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf T X hX hc) (hg T X hX hc))

theorem sub (hf : Span L R f) (hg : Span L S g) : Span L (R+S) (f-g) := by
  intro T X hX hc
  rw [map_sub,sub_eq_add_neg,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  exact add_le_add (hf T X hX hc) (hg T X hX hc)

theorem scale (hf : Span L R f) (a : ℝ) : Span L (|a| * R) (a • f) := by
  intro T X hX hc
  rw [map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf T X hX hc) (abs_nonneg _)

theorem sum {ι : Type} (s : Finset ι) (F : ι → Column) (h : ∀ i ∈ s, Span L R (F i)) :
    Span L (s.card*R) (∑ i ∈ s, F i) := by
  intro T X hX hc
  rw [map_sum,mul_assoc]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => h i hi T X hX hc

end Span

def rest (L : ℝ) (J : ℕ) := (columnsAt L J).total - unitCol

def budget (J : ℕ) : ℝ := |β⁻¹| * (1 + (3*J:ℝ) * 2) + 1 + J * 4

theorem budget_nonneg (J : ℕ) : 0 ≤ budget J := by unfold budget; positivity

theorem span_V {L : ℝ} {J : ℕ} (hl : 0 < L) (hj : 0 < J) :
    Span L (↑(3*J:ℕ)*2) (columnV L J) := by
  rw [← col_V hj,← size_V hj]
  apply Span.sum
  intro i hi
  obtain ⟨hy,hyz,hz⟩ := (Vgrid hj).inside i hi
  unfold b at hz
  rw [cell_sub hl hyz,show (2:ℝ) = 1+1 by norm_num]
  exact (Span.atom (atom_pref (.old hy (by linarith) (by linarith)))).sub
    (Span.atom (atom_pref (.old hy le_rfl (by linarith))))

theorem span_E {L : ℝ} {J : ℕ} (hl : 0 < L) (hj : 0 < J) :
    Span L (J*4) (columnE L J) := by
  rw [← col_E hj,show (J:ℝ)*4 = (Egrid hj).keys.card*4 by rw [size_E hj]]
  apply Span.sum
  intro i hi
  let y := (Egrid hj).lo i
  let z := (Egrid hj).hi i
  obtain ⟨hy,hyz,hz⟩ : 3/100 ≤ y ∧ y ≤ z ∧ z ≤ 17/100 := (Egrid hj).inside i hi
  have h0 : 0 ≤ y := by linarith
  have h (t : ℝ) (ht : c+y ≤ t) (hu : t ≤ β) : Span L (1+1) (pref L t (rangeE L y)) := by
    rw [pref_E hl h0]
    exact (Span.atom (atom_pref (.wideRow hy (hyz.trans hz) ht hu))).sub
      (Span.atom (atom_pref (.old h0 ht hu)))
  have ht : c+z ≤ β := by norm_num [c,β]; linarith
  rw [cell_sub hl hyz,show (4:ℝ) = 1+1+(1+1) by norm_num]
  exact (h _ (by linarith) ht).sub (h _ le_rfl (by linarith))

theorem rest_span {L : ℝ} {J : ℕ} (hl : 0 < L) (hj : 0 < J) :
    Span L (budget J) (rest L J) := by
  have ha : Span L 1 (whole (rangeV L b) L) :=
    Span.atom (atom_whole (.old (by norm_num [b,c,β]) (by unfold b; linarith) le_rfl))
  have hw : Span L 1 (whole (shellSet (cutoff L H) L) L) := Span.atom (atom_whole .shell)
  have hg := ((((ha.sub (span_V hl hj)).scale (-β⁻¹)).sub hw).add (span_E hl hj))
  rw [abs_neg,Nat.cast_mul,Nat.cast_ofNat] at hg
  have hh : rest L J = (-β⁻¹) • (whole (rangeV L b) L - columnV L J) -
      whole (shellSet (cutoff L H) L) L + columnE L J := by
    simp only [rest,Columns.total,Columns.base,Columns.U,columnsAt,neg_smul]
    abel
  rw [hh]
  exact hg

end PrimeGaps.Sharp
