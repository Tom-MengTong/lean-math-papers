import ConicInversion

/-! Decompose any finite interval by residues. The count uses natural
lengths and allows empty fibres. The rounding inequality is uniform. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {R : ℕ} [NeZero R]

def width (H : ℕ) (u : ZMod R) := (H + (R-1-u.val))/R

theorem width_iff (H : ℕ) (u : ZMod R) (i : ℕ) :
    i < width H u ↔ u.val + R*i < H := by
  unfold width
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le (NeZero.pos R),Nat.succ_mul,Nat.mul_comm i]
  have := u.val_lt
  omega

theorem width_near (H : ℕ) (u : ZMod R) :
    |(width H u:ℝ) - (H:ℝ)/R| ≤ 1 := by
  have hr : 0 < (R:ℝ) := by exact_mod_cast NeZero.pos R
  have h0 : H ≤ R * width H u + R := by
    have h := mt (width_iff H u (width H u)).mpr (lt_irrefl _)
    have := u.val_lt
    omega
  have h1 : width H u * R ≤ H + R := by
    have h := Nat.div_mul_le_self (H+(R-1-u.val)) R
    unfold width
    omega
  have h0' : (H:ℝ) ≤ R * (width H u:ℝ) + R := by exact_mod_cast h0
  have h1' : (width H u:ℝ) * R ≤ H + (R:ℝ) := by exact_mod_cast h1
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ hr]
    linarith
  · rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add,le_div_iff₀ hr]
    linarith

theorem split_segment (H : ℕ) (R : ℕ) [NeZero R] (f : ℕ → ℂ) :
    ∑ i ∈ range H, f i = ∑ u : ZMod R, ∑ i ∈ range (width H u), f (u.val + R*i) := by
  rw [← sum_fiberwise (range H) (fun i : ℕ => (i:ZMod R))]
  refine sum_congr rfl fun u _ => ?_
  have he (j : ℕ) (h : (j:ZMod R)=u) : u.val + R*(j/R) = j := by
    rw [← h,ZMod.val_natCast,Nat.mod_add_div]
  symm
  refine sum_bij' (fun i _ => u.val+R*i) (fun j _ => j/R) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr ((width_iff H u i).mp (mem_range.mp hi)),by simp⟩
  · intro j hj
    obtain ⟨h,h'⟩ := mem_filter.mp hj
    rw [mem_range,width_iff,he j h']
    exact mem_range.mp h
  · intro i _
    rw [Nat.add_mul_div_left _ _ (NeZero.pos R),Nat.div_eq_of_lt u.val_lt,zero_add]
  · intro j hj
    exact he j (mem_filter.mp hj).2

#print axioms width_near
#print axioms split_segment
end
end FourSelmer.Conic
