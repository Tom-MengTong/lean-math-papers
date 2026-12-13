import PrimeGaps07998.Collect

/-! Pay each hard edge on the whole tuple set. A physical hit has all its original labels. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {L c C X y z : ℝ} {G : Finset ι} {A : Sets ι} {f : Weights ι}

def edgeCharge (L X : ℝ) (A : Sets ι) (G : Finset ι) (f : Weights ι) (y z : ℝ) :=
  ∑ x ∈ full A with prodAt G x ∈ edge L X, |wtAt univ f x| * |combined y z (prodAt univ x)|

theorem edge_charge (h : Ample L c C) (e : Fejer.Ends L y z) (g : Level L X)
    (hd : Fintype.card ι ≤ 16) (ha : Positive A) (hf : Small L A f)
    (hq : ∀ x ∈ full A, (prodAt Gᶜ x:ℝ) ≤ p L 2) :
    edgeCharge L X A G f y z ≤ 26*B L^33*goal L := by
  let R := (full A).filter (fun x => prodAt G x ∈ edge L X)
  let Q := ⌊p L 2⌋₊
  let j (x : Tuple ι) := (prodAt G x,prodAt Gᶜ x)
  let w (x : Tuple ι) := |wtAt univ f x|
  let D (t : ℕ × ℕ) := |kernel y z t.1 t.2|
  have hmap (x) (hx : x ∈ R) : j x ∈ edge L X ×ˢ Icc 1 Q := by
    obtain ⟨hu,hk⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨hk,mem_Icc.mpr ⟨ha.prod hu _,Nat.le_floor (hq x hu)⟩⟩
  have hv (x) (hx : x ∈ R) : |w x| ≤ B L^16 := by
    unfold w
    rw [abs_abs]
    exact hf.wt h hd ((full_grid A) ▸ (mem_filter.mp hx).1)
  have hn (t) (ht : t ∈ edge L X ×ˢ Icc 1 Q) : |collect R j w t| ≤ B L^32 := by
    rcases t with ⟨k,q⟩
    obtain ⟨hk,hq'⟩ := mem_product.mp ht
    apply h.collect_pair hd ha G (filter_subset _ _) hv
    rw [Nat.cast_mul]
    have hk' := (g.mem.mp hk).2.trans ((g.r2 h).trans (mul_le_mul_of_nonneg_left
      g.high (by norm_num)))
    have hu := (Nat.cast_le.mpr (mem_Icc.mp hq').2).trans (Nat.floor_le (pos L 2).le)
    have := pos L 1.3
    refine (mul_le_mul hk' hu (by positivity) (by positivity)).trans ?_
    rw [mul_assoc,pmul]
    exact h.shift (by norm_num [δ,ρ,Grouping.α])
  have hb : (∑ t ∈ edge L X ×ˢ Icc 1 Q, D t) ≤ 26*B L*goal L := by
    rw [sum_product]
    exact g.total h e (Nat.floor_le (pos L 2).le)
  calc
    _ = ∑ x ∈ R, w x * D (j x) := by
      refine sum_congr rfl fun x _ => ?_
      rw [prod_split G,separated]
    _ = ∑ t ∈ edge L X ×ˢ Icc 1 Q, collect R j w t * D t := reindex hmap w D
    _ ≤ ∑ t ∈ edge L X ×ˢ Icc 1 Q, B L^32 * D t := by
      exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hn t ht)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

end PrimeGaps.HB
