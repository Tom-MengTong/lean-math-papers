import Mathlib.Data.Rat.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic

/-! A finite substitute for the volume computation in the short
solution lemma. Form a staircase of signed rectangles strictly inside
the half-sized elliptic section. The mesh will later be removed by
including the two remainders among the pigeonhole labels. -/
namespace FourSelmer.Short
open Finset
variable {A U L K : ℕ}

def band (l w : ℕ) : Finset ℤ :=
  Ioc (l:ℤ) ((l:ℤ)+w) ∪ Ico (-(l:ℤ)-w) (-(l:ℤ))

lemma band_card (l w : ℕ) : (band l w).card = 2*w := by
  have hd : Disjoint (Ioc (l:ℤ) ((l:ℤ)+w)) (Ico (-(l:ℤ)-w) (-(l:ℤ))) := by
    rw [disjoint_left]
    intro a ha hb
    simp only [mem_Ioc,mem_Ico] at *
    omega
  rw [band,card_union_of_disjoint hd,Int.card_Ioc,Int.card_Ico]
  omega

lemma band_mem {y : ℤ} {l w : ℕ} (hy : y ∈ band l w) :
    (l:ℤ) < |y| ∧ |y| ≤ (l:ℤ)+w := by
  simp only [band,mem_union,mem_Ioc,mem_Ico] at hy
  rw [abs_eq_max_neg]
  omega

/-- N records the area in a single quadrant, in millionths. -/
def Fits (A U L K j N : ℕ) : Prop :=
  ∃ s : Finset (ℤ × ℤ), s.card = 4*N*L*K ∧ ∀ v ∈ s,
    |v.1| ≤ ((j*L:ℕ):ℤ) ∧
    2*((A:ℤ)*v.1^2+(U:ℤ)*v.2^2) < (1000000:ℤ)^2*A*U

theorem first (A U L K : ℕ) : Fits A U L K 0 0 := ⟨∅,by simp,by simp⟩

theorem Fits.step {j N : ℕ} (H : Fits A U L K j N)
    (ha : 0 < A) (hu : 0 < U) (hL : L^2 ≤ 1000000*U)
    (hK : K^2 ≤ 1000000*A) (w z : ℕ) (ht : (j+w)^2+z^2 < 500000) :
    Fits A U L K (j+w) (N+w*z) := by
  obtain ⟨s,hs,h⟩ := H
  let t := band (j*L) (w*L) ×ˢ band 0 (z*K)
  have hd : Disjoint s t := by
    rw [disjoint_left]
    intro v hv ht
    exact not_lt.mpr (h v hv).1 (band_mem (mem_product.mp ht).1).1
  refine ⟨s ∪ t,?_,?_⟩
  · rw [card_union_of_disjoint hd,hs,card_product,band_card,band_card]
    ring
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · refine ⟨(h v hv).1.trans ?_,(h v hv).2⟩
    rw [add_mul]
    exact_mod_cast Nat.le_add_right _ _
  obtain ⟨hy,hz⟩ := mem_product.mp hv
  have hy' : |v.1| ≤ (((j+w)*L:ℕ):ℤ) := by
    rw [add_mul,Nat.cast_add]
    exact (band_mem hy).2
  have hz' : |v.2| ≤ ((z*K:ℕ):ℤ) := by simpa only [Nat.cast_zero,zero_add] using (band_mem hz).2
  refine ⟨hy',?_⟩
  have aux : 2*(A*((j+w)*L)^2+U*(z*K)^2) < 1000000^2*A*U := by
    rw [mul_pow (j+w),mul_pow z]
    calc
      _ ≤ 2*(A*((j+w)^2*(1000000*U))+U*(z^2*(1000000*A))) := by gcongr
      _ = ((j+w)^2+z^2)*(2000000*A*U) := by ring
      _ < 500000*(2000000*A*U) := Nat.mul_lt_mul_of_pos_right ht (by positivity)
      _ = _ := by ring
  rw [← sq_abs v.1,← sq_abs v.2]
  refine lt_of_le_of_lt ?_ (show 2*((A:ℤ)*(((j+w)*L:ℕ):ℤ)^2+(U:ℤ)*((z*K:ℕ):ℤ)^2)
    < (1000000:ℤ)^2*A*U by exact_mod_cast aux)
  gcongr

theorem staircase (ha : 0 < A) (hu : 0 < U)
    (hL : L^2 ≤ 1000000*U) (hK : K^2 ≤ 1000000*A) :
    Fits A U L K 685 360705 := by
  have a := (first A U L K).step ha hu hL hK 200 678 (by decide)
  have b := a.step ha hu hL hK 160 606 (by decide)
  have c := b.step ha hu hL hK 120 518 (by decide)
  have d := c.step ha hu hL hK 100 404 (by decide)
  have e := d.step ha hu hL hK 70 278 (by decide)
  exact e.step ha hu hL hK 35 175 (by decide)

#print axioms staircase
end FourSelmer.Short
