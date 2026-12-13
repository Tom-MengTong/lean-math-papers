import PrimeGaps07998.RosserPair

/-! Transfer the exact matrix to a rectangle of positive integers.
The extension by zero puts no constraint on the two independent columns. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Radical Finset Real Masks
variable {L t a : ℝ} {P : Finset ℕ} {u : Finset ℕ → ℝ}

def length (L a : ℝ) := ⌊exp (a*L)⌋₊
def lift (L t : ℝ) (u : Finset ℕ → ℝ) (n : ℕ) : ℂ :=
  if n ∈ (side L t).image value then (u n.primeFactors:ℂ) else 0

theorem lift_bound (L t : ℝ) (hu : ∀ A, |u A| ≤ 1) (n : ℕ) : ‖lift L t u n‖ ≤ 1 := by
  unfold lift
  split
  · rw [Complex.norm_real,Real.norm_eq_abs]; exact hu _
  · simp

theorem lift_eq (hp : P ∈ side L t) (u : Finset ℕ → ℝ) :
    lift L t u (value P) = u P := by
  rw [lift,ite_eq_left (mem_image_of_mem _ hp),value_factors (side_prime hp)]

theorem image_inj (L t : ℝ) : Set.InjOn value ↑(side L t) := by
  intro A ha B hb he
  rw [← value_factors (side_prime ha),← value_factors (side_prime hb),he]

theorem in_cap (h : t*L + overhead ≤ a*L) :
    (side L t).image value ⊆ Icc 1 (length L a) := by
  intro n hn
  obtain ⟨P,hp,rfl⟩ := mem_image.mp hn
  have h₀ := value_pos (side_prime hp)
  refine mem_Icc.mpr ⟨h₀,Nat.le_floor ((log_le_iff_le_exp (by positivity)).mp ?_)⟩
  exact (log_le_level (side_prime hp)).trans
    ((add_le_add_left (mem_side.mp hp).2 _).trans h)

theorem side_size (h : t*L + overhead ≤ a*L) :
    ((side L t).card:ℝ) ≤ exp (a*L) := by
  have hc := card_le_card (in_cap h)
  rw [card_image_of_injOn (image_inj L t),Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (exp_pos _).le)

theorem rem_eq (L : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Upper.rem (Upper.squareSet L) L (m*n) =
    Sharp.saw (exp L^2/(m*n)) ((exp L^2+exp L)/(m*n)) := by
  rw [Upper.rem,Upper.squareSet,Upper.multiples (by linarith [exp_pos L]) (Nat.mul_pos hm hn),
    Sharp.saw,← sub_div,add_sub_cancel_left,Nat.cast_mul]

theorem lift_exact (hr : 0.993*L+overhead ≤ 0.994*L) (hc : 0.250*L+overhead ≤ 0.251*L)
    (u w : Finset ℕ → ℝ) :
    (pair (rows L) (cols L) (delta L) u w:ℂ) =
      Fejer.rectangle (exp L^2) (exp L^2+exp L)
        (lift L 0.993 u) (lift L 0.250 w) (length L 0.994) (length L 0.251) := by
  let F := Fejer.each (exp L^2) (exp L^2+exp L) (lift L 0.993 u) (lift L 0.250 w)
  have hx {m : ℕ} (h : m ∉ (rows L).image value) (n : ℕ) : F m n = 0 := by
    simp only [F,Fejer.each,lift,zero_mul,ite_eq_right (show m ∉ (side L 0.993).image value from h)]
  have hy {n : ℕ} (h : n ∉ (cols L).image value) (m : ℕ) : F m n = 0 := by
    simp only [F,Fejer.each,lift,zero_mul,mul_zero,ite_eq_right (show n ∉ (side L 0.250).image value from h)]
  trans ∑ m ∈ (rows L).image value, ∑ n ∈ (cols L).image value, F m n
  · unfold pair rows cols
    simp only [Complex.ofReal_sum]
    rw [sum_image (image_inj L 0.993)]
    refine sum_congr rfl fun A hA => ?_
    rw [sum_image (image_inj L 0.250)]
    refine sum_congr rfl fun B hB => ?_
    unfold F Fejer.each delta
    rw [lift_eq hA,lift_eq hB,rem_eq L (value_pos (side_prime hA))
      (value_pos (side_prime hB)),Complex.ofReal_mul,Complex.ofReal_mul]
  · unfold Fejer.rectangle
    calc
      _ = ∑ m ∈ (rows L).image value, ∑ n ∈ Icc 1 (length L 0.251), F m n :=
        sum_congr rfl fun m _ => sum_subset (in_cap hc) fun _ _ ht => hy ht m
      _ = _ := sum_subset (in_cap hr) fun _ _ ht => sum_eq_zero fun n _ => hx ht n

end PrimeGaps.Rosser
