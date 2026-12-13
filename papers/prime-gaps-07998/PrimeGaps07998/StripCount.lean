import PrimeGaps07998.Directions

/-! Count occupied lines using their true step lengths. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Real Finset Lines

abbrev Point := ℕ × ℕ
def delta (j i : ℝ) (p : Point) := j*p.2-i*p.1

def strip (j i D : ℝ) (a b : ℕ) :=
  (Icc a b ×ˢ Icc a b).filter fun x => D ≤ delta j i x ∧ delta j i x < 2*D

variable {N K D j i : ℝ} {a b : ℕ} {p : Point}

theorem strip_mem : p ∈ strip j i D a b ↔
    (a ≤ p.1 ∧ p.1 ≤ b) ∧ (a ≤ p.2 ∧ p.2 ≤ b) ∧ D ≤ delta j i p ∧ delta j i p < 2*D := by
  simp only [strip,mem_filter,mem_product,mem_Icc,and_assoc]

namespace Direction
variable (d : Direction N K D j i)

def key (p : Point) : ℤ := d.u*p.2-d.v*p.1

def line (p : Point) (C : ℝ) : Line :=
  ⟨⟨p.1,d.u⟩,⟨p.2,d.v⟩,⟨delta j i p,j*d.v-i*d.u⟩,C⟩

theorem length : 1 ≤ d.T := by linarith [d.data.root,d.long]
theorem tp : 0 < d.T := zero_lt_one.trans_le d.length
theorem short : d.T ≤ N := by
  have hu : 1 ≤ (d.u:ℝ) := by exact_mod_cast Int.add_one_le_of_lt d.up
  exact (le_mul_of_one_le_right d.tp.le (hu.trans (le_abs_self _))).trans d.first

theorem block (p : Point) (C : ℝ) : (d.line p C).Block d.T K N D j i 1 :=
  ⟨d.tp,d.data.k,d.data.n,d.data.dp,d.data.jlo,abs_one,by simp [line],by simp [line,delta],
    d.first,d.second,d.tight⟩

theorem key_bound (hb : (b:ℝ) ≤ 2*N) (hp : p ∈ strip j i D a b) :
    |(d.key p:ℝ)| ≤ 4*N*D/(d.T*K) := by
  have hs := strip_mem.mp hp
  have hn := d.data.n
  have hd := d.data.dp
  have hk := d.data.k
  have hj := d.data.jp
  have ht := d.tp
  have hx : (p.1:ℝ) ≤ 2*N := (Nat.cast_le.mpr hs.1.2).trans hb
  have hy : |delta j i p| ≤ 2*D := by rw [abs_of_pos (hd.trans_le hs.2.2.1)];exact hs.2.2.2.le
  have he : j*(d.key p:ℝ) = d.u*delta j i p - (j*d.v-i*d.u)*p.1 := by
    unfold key delta;push_cast;ring
  have hh : d.T*|j*(d.key p:ℝ)| ≤ 4*N*D := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) ht.le).trans ?_
    have hnat := abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.1)
    rw [mul_add,abs_mul,abs_mul,hnat,← mul_assoc,← mul_assoc]
    exact (add_le_add (mul_le_mul d.first hy (abs_nonneg _) hn.le)
      (mul_le_mul d.second hx (by positivity) hd.le)).trans_eq (by ring)
  rw [abs_mul,abs_of_pos hj] at hh
  rw [le_div_iff₀' (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d.data.jlo
    (abs_nonneg _)) ht.le).trans hh

theorem count (hb : (b:ℝ) ≤ 2*N) :
    (((strip j i D a b).image d.key).card:ℝ)*d.T ≤ 9*N*D/K := by
  have hn := d.data.n
  have hd := d.data.dp
  have hk := d.data.k
  have ht := d.tp
  have hh := Line.integer_diameter ((strip j i D a b).image d.key)
    (show 0 ≤ 2*(4*N*D/(d.T*K)) by positivity) (by
      intro x hx y hy _
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      linarith only [abs_le.mp (d.key_bound hb hp),abs_le.mp (d.key_bound hb hq)])
  refine (mul_le_mul_of_nonneg_right hh ht.le).trans ?_
  have hu : d.T*K ≤ N*D := mul_le_mul d.short d.data.d hk.le hn.le
  field_simp
  linarith only [hu]

end Direction
end PrimeGaps.Strips
