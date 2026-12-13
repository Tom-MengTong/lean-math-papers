import PrimeGaps07998.ShellSource

/-! Bijection from active ordered pairs to the original labeled q column at fixed l. All factors and the full entry are transported. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open scoped ArithmeticFunction.Moebius
variable {L c C y z : ℝ} {r s a b q n m l : ℕ}

open scoped Classical

def Active (L : ℝ) (l r s : ℕ) :=
  Clean L l r ∧ Clean L l s ∧ First (smallCap L) r s ∧
    r*s*l ∈ Ioc (ground L) (ceiling L)

def indices (L : ℝ) (l : ℕ) :=
  (Icc 1 (axis L) ×ˢ Icc 1 (axis L)).filter fun a => Active L l a.1 a.2

theorem Active.map (h : Active L l r s) (hl : 0 < l) : r*s ∈ valid L l := by
  obtain ⟨hu,hv,hc,ht⟩ := h
  have hr := Nat.pos_of_ne_zero hu.1.ne_zero
  have hs := Nat.pos_of_ne_zero hv.1.ne_zero
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hs,
    (Nat.le_mul_of_pos_right _ hl).trans (mem_Ioc.mp ht).2⟩,
    (clean_mul hr hs (hc.coprime hs)).mpr ⟨hu,hv⟩,ht⟩

theorem active_surj (hL : 0 ≤ L) (hl : 0 < l) (h : q ∈ valid L l) :
    ∃ a ∈ indices L l, a.1*a.2 = q := by
  obtain ⟨hi,hq,ht⟩ := mem_filter.mp h
  obtain ⟨r,s,he,hf⟩ := first_exists (cutoff_pos hL (by norm_num : (0:ℝ) ≤ 1/25)) hq.1
  subst q
  have hp : 0 < r*s := (mem_Icc.mp hi).1
  have hr := Nat.pos_of_dvd_of_pos (dvd_mul_right r s) hp
  have hs := Nat.pos_of_dvd_of_pos (dvd_mul_left s r) hp
  obtain ⟨hc,hc'⟩ := (clean_mul hr hs (hf.coprime hs)).mp hq
  exact ⟨(r,s),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hr,hf.left hL hr hc.2.1⟩,
    mem_Icc.mpr ⟨hs,hf.right hL hs ((Nat.le_mul_of_pos_right _ hl).trans (mem_Ioc.mp ht).2)⟩⟩,
    hc,hc',hf,ht⟩,rfl⟩

theorem active_eq (hL : 0 < L) (hl : 0 < l) (e : ℕ → ℝ) :
    (∑ q ∈ valid L l, tagWeight L q * e q) =
    ∑ a ∈ indices L l, tagWeight L a.1 * tagWeight L a.2 * e (a.1*a.2) := by
  symm
  refine sum_bij (fun v _ => v.1*v.2)
    (fun _ h => (mem_filter.mp h).2.map hl) ?_ (fun _ h => by
      obtain ⟨a,ha,he⟩ := active_surj hL.le hl h
      exact ⟨a,ha,he⟩) ?_
  · rintro ⟨r,s⟩ h ⟨a,b⟩ g he
    obtain ⟨_,hu,hv,hc,_⟩ := mem_filter.mp h
    obtain ⟨_,hu',hv',hc',_⟩ := mem_filter.mp g
    obtain ⟨h₁,h₂⟩ := hc.unique hc' (Nat.pos_of_ne_zero hu.1.ne_zero)
      (Nat.pos_of_ne_zero hv.1.ne_zero) (Nat.pos_of_ne_zero hu'.1.ne_zero)
      (Nat.pos_of_ne_zero hv'.1.ne_zero) he
    exact Prod.ext h₁ h₂
  intro a ha
  obtain ⟨_,hu,hv,hc,_⟩ := mem_filter.mp ha
  have hs := Nat.pos_of_ne_zero hv.1.ne_zero
  rw [weight_join hL (Nat.pos_of_ne_zero hu.1.ne_zero) hs (hc.coprime hs)]

end PrimeGaps.HB
