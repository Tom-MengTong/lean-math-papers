import ResidueCount
import PaperScale

/-! Counting candidate products g*u before imposing any primality
restriction on the original row parameter. -/

open Finset Real
namespace FourSelmer
noncomputable section

variable {h Y g : ℕ} {Q : Finset ℕ}

def offsets (Q : Finset ℕ) (Y g : ℕ) (l : List ℕ) :=
  admissibleOffsets (negative Q g ∩ l.toFinset) 0 (Y/g+1)

def badProducts (Q : Finset ℕ) (Y : ℕ) (G : Finset ℕ) (l : List ℕ) :=
  G.biUnion fun g => (offsets Q Y g l).image (g * ·)

theorem product_witness {G : Finset ℕ} {l : List ℕ} {u : ℕ}
    (hg : g ∈ G) (hpos : 0 < g) (hy : g*u ≤ Y)
    (hu : ∀ q ∈ l, q ∈ Q → jacobiSym (g : ℤ) q = -1 → jacobiSym (u : ℤ) q = 1) :
    g*u ∈ badProducts Q Y G l := by
  refine mem_biUnion.mpr ⟨g,hg,mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hpos).mpr (by rwa [mul_comm]))),?_⟩,rfl⟩⟩
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hq
  obtain ⟨hq',hj⟩ := mem_filter.mp h₁
  simpa only [zero_add] using hu q (List.mem_toFinset.mp h₂) hq' hj

theorem tuple_modulus_le (hq : Pool ⌊cutoff h⌋₊ Q) {l : List ℕ} (hl : l ∈ tuples (2*h) Q) :
    (modulus l.toFinset : ℝ) ≤ (cutoff h)^(2*h) := by
  have he : l.toFinset.card = 2*h := by
    rw [List.toFinset_card_of_nodup (pairwise_distinct hq hl)]
    exact ((mem_tuples _ _ _).mp hl).1
  unfold modulus
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _ ∈ l.toFinset, cutoff h := by
      refine prod_le_prod₀ (fun q _ => Nat.cast_nonneg q) ?_
      intro q hq'
      have hh := ((mem_tuples _ _ _).mp hl).2.1 q (List.mem_toFinset.mp hq')
      exact (Nat.cast_le.mpr (hq _ hh).2.2).trans (Nat.floor_le (exp_pos _).le)
    _ = _ := by rw [prod_const,he]

theorem product_length (hy : ((cutoff h)^(2*h))^2 ≤ (Y:ℝ)) (hg : 0 < g) (hs : g*g ≤ Y) :
    ((Y/g+1 : ℕ):ℝ) + (cutoff h)^(2*h) ≤ 3*Y*(g:ℝ)⁻¹ := by
  have hh : (g:ℝ)*(g:ℝ) ≤ Y := by exact_mod_cast hs
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hg2 : (g:ℝ) ≤ Y := by nlinarith
  have hy1 : (cutoff h)^(2*h) * (g:ℝ) ≤ Y := by
    nlinarith [sq_nonneg ((cutoff h)^(2*h) - (g:ℝ))]
  have hy2 : ((Y/g:ℕ) : ℝ) * g ≤ Y := by
    exact_mod_cast Nat.div_mul_le_self Y g
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr hg),Nat.cast_add,Nat.cast_one]
  linarith

theorem offsets_sum (hq : Pool ⌊cutoff h⌋₊ Q)
    (hy : ((cutoff h)^(2*h))^2 ≤ (Y:ℝ)) (hg : 0 < g) (hs : g*g ≤ Y) :
    ∑ l ∈ tuples (2*h) Q, ((offsets Q Y g l).card:ℝ) ≤
      3*Y*(g:ℝ)⁻¹ * weightedCount (2*h) Q (negative Q g) := by
  have h₁ := average_offsets hq (2*h) (negative Q g) (fun _ => 0) (Y/g+1)
    ((cutoff h)^(2*h)) (fun _ hl => tuple_modulus_le hq hl)
  refine h₁.trans (mul_le_mul_of_nonneg_right (product_length hy hg hs) ?_)
  unfold weightedCount
  exact sum_nonneg fun _ _ => by positivity

theorem products_sum (hq : Pool ⌊cutoff h⌋₊ Q)
    (hy : ((cutoff h)^(2*h))^2 ≤ (Y:ℝ)) (G : Finset ℕ)
    (hg : ∀ g ∈ G, 0 < g ∧ g*g ≤ Y) :
    ∑ l ∈ tuples (2*h) Q, ((badProducts Q Y G l).card:ℝ) ≤
      3*Y*∑ g ∈ G, (g:ℝ)⁻¹ * weightedCount (2*h) Q (negative Q g) := by
  calc
    _ ≤ ∑ l ∈ tuples (2*h) Q, ∑ g ∈ G, ((offsets Q Y g l).card:ℝ) := by
      refine sum_le_sum fun l _ => ?_
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun g he => ?_
      rw [← mul_assoc]
      exact offsets_sum hq hy (hg g he).1 (hg g he).2

#print axioms product_witness
#print axioms products_sum
end
end FourSelmer
