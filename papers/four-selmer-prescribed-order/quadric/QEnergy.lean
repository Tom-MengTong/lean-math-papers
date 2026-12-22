import QuadTable

/-! Two Cauchy inequalities reduce the four-variable mass to the
energy of the one-variable difference of squares. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Box
noncomputable section
abbrev Pair := ℤ × ℤ
def square (P : ℕ) := (Quad.interval P) ×ˢ (Quad.interval P)
def hits (P : ℕ) (f g : Pair → ℤ) :=
  (Quad.cube P).filter fun x => f x.1 = g x.2

def num (P : ℕ) (f : Pair → ℤ) (z : ℤ) :=
  ((square P).filter fun x => f x = z).card

def energy (P : ℕ) (f : Pair → ℤ) := (hits P f f).card

lemma hits_eq {P : ℕ} {f : Pair → ℤ} (g : Pair → ℤ) (t : Finset ℤ)
    (h : ∀ x ∈ square P, f x ∈ t) :
    (hits P f g).card = ∑ z ∈ t, num P f z * num P g z := by
  rw [card_eq_sum_card_fiberwise (f:=fun x : Pt => f x.1) (t:=t)
    (by intro x hx; exact h _ (mem_product.mp (mem_filter.mp hx).1).1)]
  refine sum_congr rfl fun z _ => ?_
  rw [num,num,←card_product]
  congr 1
  ext x
  simp only [hits,mem_filter,mem_product,show Quad.cube P = square P ×ˢ square P from rfl]
  constructor
  · rintro ⟨⟨⟨hx,hy⟩,e⟩,hz⟩
    exact ⟨⟨hx,hz⟩,hy,e.symm.trans hz⟩
  · rintro ⟨⟨hx,hz⟩,hy,hz'⟩
    exact ⟨⟨⟨hx,hy⟩,hz.trans hz'.symm⟩,hz⟩

lemma cauchy (P : ℕ) (f g : Pair → ℤ) :
    2 * (hits P f g).card ≤ energy P f + energy P g := by
  let t := (square P).image f ∪ (square P).image g
  have hf : ∀ x ∈ square P, f x ∈ t := fun x h => mem_union_left _ (mem_image_of_mem _ h)
  have hg : ∀ x ∈ square P, g x ∈ t := fun x h => mem_union_right _ (mem_image_of_mem _ h)
  rw [energy,energy,hits_eq g t hf,hits_eq f t hf,hits_eq g t hg,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  nlinarith [sq_nonneg ((num P f z:ℤ) - num P g z)]

lemma injective (P : ℕ) (f : Pair → ℤ) (k : ℤ → ℤ) (h : Function.Injective k) :
    energy P (fun x => k (f x)) = energy P f := by
  simp only [energy,hits,h.eq_iff]

def diff (x : Pair) := x.1^2 - x.2^2
def cross (x : Pt) : Pt := ((x.1.1,x.2.1),(x.1.2,x.2.2))

lemma norm_energy (P : ℕ) (A : ℤ) (hA : A ≠ 0) :
    energy P (normZ A) ≤ energy P diff := by
  have hs : energy P (normZ A) ≤ (hits P diff (fun x => A * diff x)).card := by
    refine card_le_card_of_injOn cross ?_ ?_
    · intro x hx
      obtain ⟨hm,he⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨?_,?_⟩
      · simp only [Quad.cube,cross,mem_product] at hm ⊢
        exact ⟨⟨hm.1.1,hm.2.1⟩,hm.1.2,hm.2.2⟩
      simp only [normZ,cross,diff] at he ⊢
      linarith
    · exact (show Function.Injective cross from
        Function.LeftInverse.injective (g:=cross) (fun _ => rfl)).injOn
  have hc := cauchy P diff (fun x => A * diff x)
  rw [injective P diff (fun z => A*z) (mul_right_injective₀ hA)] at hc
  omega

lemma total (G : Quad) (h : G.Size) : G.T.card ≤ energy G.P diff := by
  have hc : G.c ≠ 0 := by have := h.c.1; omega
  have hd : G.d ≠ 0 := by have := h.d.1; omega
  have ha : G.A ≠ 0 := by intro he; have := h.a.1; simp [he] at this
  have hb : G.B ≠ 0 := by intro he; have := h.b.1; simp [he] at this
  have e : G.T = hits G.P (fun x => G.c * normZ G.A x) (fun y => G.b - G.d * normZ G.B y) := by
    ext x; simp only [Quad.T,hits,mem_filter]; rw [Quad.value,eq_sub_iff_add_eq]
  rw [e]
  have hh := cauchy G.P (fun x => G.c * normZ G.A x) (fun y => G.b - G.d * normZ G.B y)
  rw [injective G.P _ (fun z => G.c*z) (mul_right_injective₀ hc),
    injective G.P _ (fun z => G.b-G.d*z) (by
      intro x y hxy; exact mul_left_cancel₀ hd (sub_right_inj.mp hxy))] at hh
  have := norm_energy G.P G.A ha
  have := norm_energy G.P G.B hb
  omega

#print axioms total
end
end FourSelmer.Arc.Box
