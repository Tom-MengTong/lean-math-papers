import PrimeGaps07998.StripCount

/-! Primitive integer coordinates on a determinant fibre. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Lines Finset

def between (x y z : ℝ) := x ≤ y ∧ y ≤ z ∨ z ≤ y ∧ y ≤ x

theorem affine_between (f : Aff) {t r : ℝ} (ht : t ∈ Set.Icc 0 r) :
    between (f.eval 0) (f.eval t) (f.eval r) := by
  unfold between Aff.eval
  rcases le_total 0 f.step with hh | hh
  · left
    exact ⟨by gcongr;exact ht.1,by gcongr;exact ht.2⟩
  · right
    exact ⟨add_le_add_right (mul_le_mul_of_nonpos_left ht.2 hh) _,
      add_le_add_right (mul_le_mul_of_nonpos_left ht.1 hh) _⟩

namespace Direction
variable {N K D j i : ℝ} {p q : Point} {t r : ℤ} (d : Direction N K D j i)

def along (p : Point) (t : ℤ) : Point :=
  ((p.1+d.u*t : ℤ).toNat,(p.2+d.v*t : ℤ).toNat)

def through (p q : Point) (t : ℤ) : Prop :=
  (p.1:ℤ)+d.u*t=q.1 ∧ (p.2:ℤ)+d.v*t=q.2

theorem covers (he : d.key q = d.key p) : ∃ t : ℤ, d.through p q t := by
  have eq : d.u*((q.2:ℤ)-p.2) = d.v*((q.1:ℤ)-p.1) := by
    unfold key at he;linear_combination he
  have hd : d.u ∣ (q.1:ℤ)-p.1 := d.cop.dvd_of_dvd_mul_left
    (show d.u ∣ d.v*((q.1:ℤ)-p.1) from ⟨_,eq.symm⟩)
  obtain ⟨k,hk⟩ := hd
  have hk' : (q.2:ℤ)-p.2 = d.v*k := by
    apply mul_left_cancel₀ d.up.ne'
    rw [eq,hk];ring
  exact ⟨k,by unfold through;constructor <;> omega⟩

theorem through_unique (ht : d.through p q t) (hr : d.through p q r) : t = r :=
  mul_left_cancel₀ d.up.ne' (add_left_cancel (ht.1.trans hr.1.symm))

theorem through_key (ht : d.through p q t) : d.key q = d.key p := by
  unfold key
  rw [← ht.1,← ht.2];ring

theorem through_point (ht : d.through p q t) : d.along p t = q := by
  unfold along;rw [ht.1,ht.2];simp

theorem evaluate (C : ℝ) (ht : d.through p q t) :
    (d.line p C).m.eval t = q.1 ∧ (d.line p C).m'.eval t = q.2 ∧
      (d.line p C).d.eval t = delta j i q := by
  have h₁ : (p.1:ℝ)+d.u*t=q.1 := by exact_mod_cast ht.1
  have h₂ : (p.2:ℝ)+d.v*t=q.2 := by exact_mod_cast ht.2
  refine ⟨h₁,h₂,?_⟩
  simp only [line,Aff.eval,delta]
  rw [← h₁,← h₂];ring

theorem inside_step (C : ℝ) (hp : 0 ≤ (d.line p C).m.eval t)
    (hq : 0 ≤ (d.line p C).m'.eval t) : d.through p (d.along p t) t := by
  simp only [line,Aff.eval] at hp hq
  exact ⟨(Int.toNat_of_nonneg (show 0 ≤ (p.1:ℤ)+d.u*t by exact_mod_cast hp)).symm,
    (Int.toNat_of_nonneg (show 0 ≤ (p.2:ℤ)+d.v*t by exact_mod_cast hq)).symm⟩

end Direction
end PrimeGaps.Strips
