import QCut
/-! Which joint frequencies actually vanish on the integer lattice?
Testing one complete product of the two moduli retains exactly the
zero real frequency, without any coprimality restriction. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {l R : ℕ} [NeZero l] [NeZero R]
def probe (R : ℕ) [NeZero R] (w : ZMod R) (z : ZMod l) : ℤ := w.val + (R:ℤ)*z.val
lemma sum_phase (m : ℕ) [NeZero m] (x : ℝ) (ht : E (m*x) = 1) :
    (∑ w : ZMod m, E (x * w.val)) = if E x = 1 then (m:ℂ) else 0 := by
  trans ∑ n ∈ range m, E (n*x)
  · refine sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
    · exact fun w _ => mem_range.mpr w.val_lt
    · exact fun _ _ _ _ hh => ZMod.val_injective m hh
    · exact fun n hn => ⟨n,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hn)⟩
    · intro w _; rw [mul_comm]
  simp only [Farey.E_pow] at ht ⊢
  split_ifs with hh
  · simp [hh]
  have h := geom_sum_mul (E x) m
  rw [ht,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hh)

lemma probe_sum (v : ZMod R) (c : ZMod l) :
    (∑ w : ZMod R, ∑ z : ZMod l, E (freq v c * probe R w z)) =
      if freq v c = 0 then (R:ℂ)*l else 0 := by
  have ht : E (l * (R * freq v c)) = 1 := by
    refine Farey.E_one.mpr ⟨((l:ℤ)*v.val - (R:ℤ)*c.val),?_⟩
    have hl : (0:ℝ) < l := by exact_mod_cast NeZero.pos l
    have hr : (0:ℝ) < R := by exact_mod_cast NeZero.pos R
    unfold freq posZ
    push_cast
    field_simp
  have hh (w : ZMod R) (z : ZMod l) : E (freq v c * probe R w z) =
      E (freq v c * w.val) * E ((R * freq v c)*z.val) := by
    rw [←E_add]
    congr 1
    unfold probe
    push_cast
    ring
  simp only [hh,←mul_sum,sum_phase l _ ht,←sum_mul]
  by_cases he : freq v c = 0
  · simp [he,ZMod.card]
  rw [ite_eq_right he]
  by_cases h₀ : E (R*freq v c) = 1
  · have hn : E (freq v c) ≠ 1 := by
      intro h
      have h' := E_min (freq v c)
      rw [h,sub_self,norm_zero] at h'
      apply he
      exact (rem_eq_zero v c).mp (abs_eq_zero.mp (by linarith [abs_nonneg (remZ (freq v c))]))
    rw [sum_phase R _ h₀,ite_eq_right hn,zero_mul]
  rw [ite_eq_right h₀,mul_zero]

#print axioms probe_sum
end
end FourSelmer.Arc.Expand
