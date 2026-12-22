import QEnergy
import Mathlib.Tactic.LinearCombination
/-! Parameterize equal integer products by primitive directions.
The zero first column is kept separately. No sign restrictions. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Box
noncomputable section
variable {u w v z : ℤ} {H m : ℕ}

lemma primitive (h : u ≠ 0 ∨ w ≠ 0) (e : u*v = w*z) :
    ∃ a b g k : ℤ, 0 < g ∧ u = g*a ∧ w = g*b ∧ v = k*b ∧ z = k*a := by
  let g := u.gcd w
  have hg : 0 < g := by
    rcases h with hu | hw
    · exact Int.gcd_pos_of_ne_zero_left _ hu
    · exact Int.gcd_pos_of_ne_zero_right _ hw
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left u w
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right u w
  have hc : IsCoprime a b := by
    have hh := Nat.coprime_div_gcd_div_gcd (m:=u.natAbs) (n:=w.natAbs) hg
    change (u.natAbs / g).Coprime (w.natAbs / g) at hh
    change u = (g:ℤ)*a at ha
    change w = (g:ℤ)*b at hb
    rw [ha,hb,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,
      Nat.mul_div_cancel_left _ hg,Nat.mul_div_cancel_left _ hg] at hh
    exact Int.isCoprime_iff_nat_coprime.mpr hh
  obtain ⟨r,s,hrs⟩ := hc
  have hg' : 0 < (u.gcd w:ℤ) := by exact_mod_cast hg
  have he : a*v = b*z := mul_left_cancel₀ hg'.ne' (by rw [←mul_assoc,←ha,←mul_assoc,←hb,e])
  refine ⟨a,b,_,r*z+s*v,hg',ha,hb,?_,?_⟩
  · linear_combination -v*hrs + r*he
  · linear_combination -z*hrs - s*he

def ints (H : ℕ) := Icc (-(H:ℤ)) (H:ℤ)
def border (m : ℕ) : Finset ℤ := {(m:ℤ),-(m:ℤ)}
def rim (m : ℕ) := (border m ×ˢ ints m) ∪ (ints m ×ˢ border m)
def draw (p : Pair × Pair) : Pt :=
  ((p.2.1*p.1.1,p.2.2*p.1.2),(p.2.1*p.1.2,p.2.2*p.1.1))
def chart (H m : ℕ) :=
  (rim m ×ˢ (ints (H/m) ×ˢ ints (H/m))).image draw
def nulls (H : ℕ) := (ints H ×ˢ ints H).image (fun p => (((0:ℤ),p.1),((0:ℤ),p.2)))
def cover (H : ℕ) := nulls H ∪ (Icc 1 H).biUnion (chart H)

lemma mem_ints : u ∈ ints H ↔ u.natAbs ≤ H := by
  rw [ints,mem_Icc]
  omega

lemma mem_rim (a b : ℤ) : (a,b) ∈ rim (max a.natAbs b.natAbs) := by
  simp only [rim,mem_union,mem_product,mem_ints,border,mem_insert,mem_singleton]
  omega

lemma height {g a b : ℤ} (h : (g*a).natAbs ≤ H) (h' : (g*b).natAbs ≤ H) :
    g.natAbs * max a.natAbs b.natAbs ≤ H := by
  rw [Int.natAbs_mul] at h h'
  rcases le_total a.natAbs b.natAbs with he|he
  · rwa [max_eq_right he]
  · rwa [max_eq_left he]

lemma classify (hu : u.natAbs ≤ H) (hv : v.natAbs ≤ H)
    (hw : w.natAbs ≤ H) (hz : z.natAbs ≤ H) (e : u*v = w*z) :
    ((u,v),(w,z)) ∈ cover H := by
  rw [cover,mem_union]
  by_cases he : u ≠ 0 ∨ w ≠ 0
  · right
    obtain ⟨a,b,g,k,hg,rfl,rfl,rfl,rfl⟩ := primitive he e
    have hm : 0 < max a.natAbs b.natAbs := by
      by_contra! hn
      simp [show a = 0 by omega,show b = 0 by omega] at he
    have ht := height hu hw
    have hl := height hz hv
    have hm' : max a.natAbs b.natAbs ≤ H :=
      (le_mul_of_one_le_left (Nat.zero_le _) (by omega : 1 ≤ g.natAbs)).trans ht
    refine mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨hm,hm'⟩,?_⟩
    exact mem_image.mpr ⟨((a,b),(g,k)),mem_product.mpr ⟨mem_rim a b,mem_product.mpr
      ⟨mem_ints.mpr ((Nat.le_div_iff_mul_le hm).mpr ht),
       mem_ints.mpr ((Nat.le_div_iff_mul_le hm).mpr hl)⟩⟩,rfl⟩
  · left
    push Not at he
    exact mem_image.mpr ⟨(v,z),mem_product.mpr ⟨mem_ints.mpr hv,mem_ints.mpr hz⟩,by simp [he]⟩

#print axioms classify
end
end FourSelmer.Arc.Box
