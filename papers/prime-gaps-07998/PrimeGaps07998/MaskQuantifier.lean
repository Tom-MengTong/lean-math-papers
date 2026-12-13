import PrimeGaps07998.MaskFormula

/-! Quantifying over one column's bounded list of labels preserves the
uniform exponent. The index sets themselves may vary with the scale. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Masks.Thin
open Finset
open scoped Classical
variable {ι α β γ : Type} [Inhabited γ]

theorem allLeft {S : ι → α → Finset γ} {k : ℕ} {F : ι → α → β → γ → Prop}
    (hs : ∀ i x, (S i x).card ≤ k)
    (hp : Thin (fun i (x : α × γ) y => F i x.1 y x.2)) :
    Thin (fun i x y => ∀ z ∈ S i x, F i x y z) := by
  induction k generalizing S with
  | zero =>
    refine (left (fun (_ : ι) (_ : α) => True)).congr ?_
    intro i x y
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero (hs i x))]
  | succ k ih =>
    let t (i : ι) (x : α) := if h : (S i x).Nonempty then h.choose else default
    have ht (i : ι) (x : α) (h : (S i x).Nonempty) : t i x ∈ S i x := by
      simpa only [t,dite_eq_left h] using h.choose_spec
    have hk (i : ι) (x : α) : ((S i x).erase (t i x)).card ≤ k := by
      by_cases h : (S i x).Nonempty
      · rw [card_erase_of_mem (ht i x h)]
        have := hs i x
        omega
      · simp [not_nonempty_iff_eq_empty.mp h]
    have h₀ := ih (S:=fun i x => (S i x).erase (t i x)) hk
    have h₁ : Thin (fun i x y => F i x y (t i x)) :=
      hp.pull (fun i x => (x,t i x)) (fun _ y => y)
    refine (((left (fun i x => t i x ∈ S i x)).imp h₁).both h₀).congr ?_
    intro i x y
    constructor
    · rintro ⟨ha,hb⟩ z hz
      by_cases he : z = t i x
      · subst z; exact ha hz
      · exact hb z (mem_erase.mpr ⟨he,hz⟩)
    · exact fun h => ⟨h _,fun z hz => h z (mem_erase.mp hz).2⟩

theorem allRight {S : ι → β → Finset γ} {k : ℕ} {F : ι → α → β → γ → Prop}
    (hs : ∀ i y, (S i y).card ≤ k)
    (hp : Thin (fun i x (y : β × γ) => F i x y.1 y.2)) :
    Thin (fun i x y => ∀ z ∈ S i y, F i x y z) :=
  (allLeft (F:=fun i y x z => F i x y z) hs hp.swap).swap

end PrimeGaps.Masks.Thin
