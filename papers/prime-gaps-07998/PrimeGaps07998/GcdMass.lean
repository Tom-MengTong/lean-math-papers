import PrimeGaps07998.FixedDeterminant
import PrimeGaps07998.Mass

/-! Sum the actual gcd over a rectangle before restricting either coordinate. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset

def rect (J R : ℕ) := Icc 1 J ×ˢ Icc 1 R

theorem multiples {d : ℕ} (hd : 0 < d) (J : ℕ) :
    (((Icc 1 J).filter (d ∣ ·)).card:ℝ) ≤ (J:ℝ)/d := by
  have hm : (Icc 1 J).filter (fun k => k*d ≤ J) = Icc 1 (J/d) := by
    ext k
    simp only [mem_filter,mem_Icc, ← Nat.le_div_iff_mul_le hd]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,h.2⟩⟩
  have h := sum_multiples hd J (fun _ => 1)
  rw [hm] at h
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at h
  rw [h,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self J d

theorem divisibility_sum {d : ℕ} (hd : 0 < d) (J R : ℕ) :
    (∑ x ∈ rect J R, if d ∣ x.1 ∧ d ∣ x.2 then (d:ℝ) else 0) ≤
      (J:ℝ)*R*(d:ℝ)⁻¹ := by
  have he : (rect J R).filter (fun x => d ∣ x.1 ∧ d ∣ x.2) =
      (Icc 1 J).filter (d ∣ ·) ×ˢ (Icc 1 R).filter (d ∣ ·) := by
    ext z; simp only [rect,mem_filter,mem_product];tauto
  rw [← sum_filter,he,sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
  calc
    _ ≤ ((J:ℝ)/d)*((R:ℝ)/d)*d :=
      mul_le_mul_of_nonneg_right (mul_le_mul (multiples hd J) (multiples hd R)
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem gcd_sum (J R : ℕ) :
    (∑ x ∈ rect J R, (g x:ℝ)) ≤ (J:ℝ)*R*(harmonic J:ℝ) := by
  calc
    _ ≤ ∑ x ∈ rect J R, ∑ d ∈ Icc 1 J,
      if d ∣ x.1 ∧ d ∣ x.2 then (d:ℝ) else 0 := by
      refine sum_le_sum ?_
      intro x hx
      obtain ⟨hj,hJ⟩ := mem_Icc.mp (mem_product.mp hx).1
      have h : g x ∈ Icc 1 J := mem_Icc.mpr ⟨g_pos hj,(Nat.le_of_dvd hj (Nat.gcd_dvd_left x.1 x.2)).trans hJ⟩
      have h' : g x ∣ x.1 ∧ g x ∣ x.2 := ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
      simpa only [ite_eq_left h'] using single_le_sum
        (f:=fun d => if d ∣ x.1 ∧ d ∣ x.2 then (d:ℝ) else 0)
        (fun _ _ => by split <;> positivity) h
    _ ≤ _ := by
      rw [sum_comm,harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast]
      exact sum_le_sum fun d h => divisibility_sum (mem_Icc.mp h).1 J R

structure Box (U : Finset Pair) (K R : ℝ) : Prop where
  k : 1 ≤ K
  r : 1 ≤ R
  fst : ∀ x ∈ U, K ≤ x.1 ∧ (x.1:ℝ) ≤ 2*K
  snd : ∀ x ∈ U, R ≤ x.2 ∧ (x.2:ℝ) ≤ 2*R

variable {K R : ℝ} {U : Finset Pair} {x : Pair}

theorem Box.fst_pos (h : Box U K R) (hx : x ∈ U) : 0 < x.1 :=
  Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (h.k.trans (h.fst x hx).1))

theorem Box.snd_pos (h : Box U K R) (hx : x ∈ U) : 0 < x.2 :=
  Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (h.r.trans (h.snd x hx).1))

theorem Box.same (h : Box U K R) (hx : x ∈ U) {y : Pair} (hy : y ∈ U) : y.1 ≤ 2*x.1 := by
  have hh := (h.fst _ hy).2.trans (mul_le_mul_of_nonneg_left (h.fst _ hx).1
    (by norm_num : (0:ℝ) ≤ 2))
  exact_mod_cast hh

theorem Box.sub (h : Box U K R) : U ⊆ rect ⌊2*K⌋₊ ⌊2*R⌋₊ := by
  intro x hx
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨h.fst_pos hx,Nat.le_floor (h.fst x hx).2⟩,
    mem_Icc.mpr ⟨h.snd_pos hx,Nat.le_floor (h.snd x hx).2⟩⟩

theorem Box.bound_card (h : Box U K R) : (U.card:ℝ) ≤ 4*K*R := by
  have hk := h.k
  have hr := h.r
  have hh := card_le_card h.sub
  simp only [rect,card_product,Nat.card_Icc,Nat.add_sub_cancel] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,show (4:ℝ)*K*R = (2*K)*(2*R) by ring]
  exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (by positivity) (by positivity)

theorem Box.gcd_mass (h : Box U K R) :
    (∑ x ∈ U, (g x:ℝ)) ≤ 4*K*R*(1+Real.log (2*K)) := by
  have hk := h.k
  have hr := h.r
  refine (sum_le_sum_of_subset_of_nonneg h.sub (by intros;positivity)).trans
    ((gcd_sum _ _).trans ?_)
  have h1 : (0:ℝ) < ⌊2*K⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith))
  rw [show (4:ℝ)*K*R = (2*K)*(2*R) by ring]
  exact mul_le_mul
    (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      (by positivity) (by positivity))
    ((harmonic_le_one_add_log _).trans
      (add_le_add_right (Real.log_le_log h1 (Nat.floor_le (by positivity))) _))
    (by rw [harmonic_eq_sum_Icc,Rat.cast_sum];simp only [Rat.cast_inv,Rat.cast_natCast];positivity)
    (by positivity)

end PrimeGaps.Ratios
