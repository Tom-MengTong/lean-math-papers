import MixedSite
import ZVSite

/-! Choose the chart before evaluating the symbols. In the split case
the common coordinate at infinity is the localized global square root.
In the nonsplit case the affine denominator cannot vanish. -/
noncomputable section
open TauCeti
namespace FourSelmer.Bridge
open FourSelmer.Place

variable {A B p : ℕ} [Fact p.Prime] {a c : Point A} {R : ℚ}
    {s : SeparableClosure ℚ_[p]}
local notation "K" => ℚ_[p]
local notation "L" => SeparableClosure K
local notation "φ" => algebraMap K L

def Chart (s : L) (u v w t : K) : Prop := t = 1 ∨ t = 0 ∧ φ u = s ∧ v = 1 ∧ w = 1

theorem denominator (u v t : K) (eq : u^2 - A*v^2 = a.N*t^2)
    (n : a.tangent u v t ≠ 0)
    (q : s^2 = A) (k : ¬∃ r : K, φ r = s) : t ≠ 0 := by
  intro z
  rw [z] at eq n
  have f : u^2 = A*v^2 := sub_eq_zero.mp (by simpa using eq)
  have nv : v ≠ 0 := by
    intro h
    have t' : u = 0 := by simpa [h] using f
    exact n (by rw [Point.tangent,t',h];ring)
  have e : (φ (u/v))^2 = s^2 := by
    rw [←map_pow,div_pow,f,mul_div_cancel_right₀ _ (pow_ne_zero 2 nv),map_natCast,q]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with j|j
  · exact k ⟨_,j⟩
  exact k ⟨-(u/v),by rw [map_neg,j,neg_neg]⟩

theorem infinity_nz (a : Point A) {r : K} (q : s^2 = A) (k : φ r = s)
    (z : s ≠ 0) : r^2 = A ∧ a.tangent r 1 0 ≠ 0 := by
  have m : r^2 = A := (φ).injective (by rw [map_pow,k,q,map_natCast])
  have w : r ≠ 0 := fun h => z (by rw [←k,h,map_zero])
  refine ⟨m,?_⟩
  have eq : a.tangent r 1 0 = r*a.val (-r) := by
    rw [Point.tangent,Point.val,←m];ring
  rw [eq]
  exact mul_ne_zero w (a.val_ne (by rw [neg_sq,m]))

theorem inner_chart (q : s^2 = A) (z : s ≠ 0) (v : Nonempty (Site a c p)) :
    ∃ f : Site a c p, Chart s f.u f.v f.w f.t := by
  by_cases k : ∃ r : K, φ r = s
  · obtain ⟨r,t⟩ := k
    obtain ⟨m,n⟩ := infinity_nz a q t z
    exact ⟨⟨r,1,1,0,by simp [m],by simp [m],n,(infinity_nz c q t z).2⟩,
      Or.inr ⟨rfl,t,rfl,rfl⟩⟩
  obtain ⟨f⟩ := v
  obtain ⟨g,l,_⟩ := f.scaled (denominator _ _ _ f.left f.left_nz q k) (one_ne_zero : (1:ℕ) ≠ 0)
  exact ⟨g,Or.inl l⟩

theorem mixed_chart (q : s^2 = A) (z : s ≠ 0) (v : Nonempty (MSite a R p)) :
    ∃ f : MSite a R p, Chart s f.y f.z (-f.x) f.t := by
  by_cases k : ∃ r : K, φ r = s
  · obtain ⟨r,t⟩ := k
    obtain ⟨m,n⟩ := infinity_nz a q t z
    exact ⟨⟨-1,r,1,0,by simp [m],by simp,n,by norm_num⟩,
      Or.inr ⟨rfl,t,rfl,neg_neg _⟩⟩
  obtain ⟨f⟩ := v
  obtain ⟨g,l,_⟩ := f.scaled (denominator _ _ _ f.first f.nz q k) (one_ne_zero : (1:ℕ) ≠ 0)
  exact ⟨g,Or.inl l⟩

#print axioms inner_chart
#print axioms mixed_chart
end FourSelmer.Bridge
