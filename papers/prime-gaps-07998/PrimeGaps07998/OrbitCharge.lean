import PrimeGaps07998.Tower
import PrimeGaps07998.CellEnergy

/-! Putting the ordered frequency labels back after summing m,m'.
Only the frequency coefficients may be arbitrary here. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Finset Ratios Osc Saddle
open scoped ComplexConjugate

def carrier (J : Finset ℕ) (a b : ℕ) := J ×ˢ Icc a b
structure Frame (J : Finset ℕ) (a b : ℕ) (K N : ℝ) : Prop where
  lo : N ≤ a
  hi : (b:ℝ) ≤ 2*N
  freq : ∀ j ∈ J, (j:ℝ) ∈ Set.Icc K (2*K)

def jointTerm (Q Y w : ℝ) (f : ℕ → ℂ) (x y : Pair) :=
  f x.1 * conj (f y.1) * peak Q Y w (slope x - slope y)
def positivePart (Q Y w R : ℝ) (f : ℕ → ℂ) (x y : Pair) :=
  if R ≤ (det x y:ℝ) then jointTerm Q Y w f x y else 0

variable {c C U Q H V Y N K R B w : ℝ} {a b : ℕ} {J : Finset ℕ} {f : ℕ → ℂ}

theorem Frame.card (h : Frame J a b K N) (hk : 1 ≤ K) : (J.card:ℝ) ≤ 2*K := by
  have hs : J ⊆ Icc 1 ⌊2*K⌋₊ := by
    intro j hj
    have he := h.freq j hj
    exact mem_Icc.mpr ⟨by exact_mod_cast hk.trans he.1,Nat.le_floor he.2⟩
  have hh := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by linarith))

theorem Frame.box (h : Frame J a b K N) (hk : 1 ≤ K) (hn : 1 ≤ N) :
    Box (carrier J a b) K N := by
  refine ⟨hk,hn,fun x hx => h.freq x.1 (mem_product.mp hx).1,?_⟩
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp hx).2
  exact ⟨h.lo.trans (Nat.cast_le.mpr hl),(Nat.cast_le.mpr hu).trans h.hi⟩

theorem swap_term (Q Y w : ℝ) (f : ℕ → ℂ) (x y : Pair) :
    jointTerm Q Y w f y x = conj (jointTerm Q Y w f x y) := by
  have he (q : ℤ) : value Q (Y*(slope y-slope x)) q =
      conj (value Q (Y*(slope x-slope y)) q) := by
    rw [value,value,← neg_sub (slope x),mul_neg,neg_div,e_neg,map_mul,Complex.conj_ofReal]
  simp only [jointTerm,peak,full,he,map_mul,map_sum,starRingEnd_self_apply,
    Complex.conj_ofReal,cut,abs_sub_comm (slope y) (slope x)]
  ring

theorem rearrange (Q Y w R : ℝ) (f : ℕ → ℂ) (h : Frame J a b K N) (hn : 0 < N) :
    (∑ x ∈ carrier J a b, ∑ y ∈ carrier J a b, positivePart Q Y w R f x y) =
      ∑ j ∈ J, ∑ i ∈ J, f j * conj (f i) *
        ∑ p ∈ Icc a b ×ˢ Icc a b with R ≤ delta j i p, peak Q Y w (quotient j i p) := by
  simp only [carrier,sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter,sum_product,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hh => ?_
  have hp : 0 < (m:ℝ) := hn.trans_le (h.lo.trans (Nat.cast_le.mpr (mem_Icc.mp hm).1))
  have hq : 0 < (n:ℝ) := hn.trans_le (h.lo.trans (Nat.cast_le.mpr (mem_Icc.mp hh).1))
  have he : (j:ℝ)/m-(i:ℝ)/n = (j*n-i*m:ℝ)/(m*n) := by field_simp
  simp only [positivePart,jointTerm,det,Ratios.slope,delta,quotient,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    he,mul_comm (m:ℝ) (i:ℝ)]
  change (if R ≤ (j:ℝ)*n-i*m then _ else (0:ℂ)) = _ * (if R ≤ (j:ℝ)*n-i*m then _ else (0:ℂ))
  rw [mul_ite,mul_zero]

end PrimeGaps.Strips
