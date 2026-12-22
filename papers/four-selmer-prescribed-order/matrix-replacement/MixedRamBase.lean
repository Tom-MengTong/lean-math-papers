import MixedSite
/-! One z per fixed norm point. It is chosen before any variable
prime or target is specified. -/
namespace FourSelmer.Place
noncomputable section
open scoped Classical
variable {a : ℕ} [Fact a.Prime] (e : Point a)

structure BaseAt (e : Point a) (z : ℤ_[a]) : Prop where
  unit : ‖(z:ℚ_[a])‖ = 1
  eqn : (e.N:ℚ_[a]) = -(a:ℚ_[a])*(z:ℚ_[a])^2
  nz : e.tangent 0 (z:ℚ_[a]) 1 ≠ 0
  reduce : ∀ b : ℚ_[a], b ≠ 0 → H a (e.tangent 0 z 1) b = H a (a*2) b

def zPick : ℤ_[a] := if h : ∃ z, BaseAt e z then h.choose else 0

theorem base_at (h2 : a ≠ 2) (ha : ‖(e.N:ℚ_[a])/a‖ = 1) : BaseAt e (zPick e) := by
  have he : ∃ z, BaseAt e z := by
    have hp := (Fact.out : a.Prime).squarefree
    obtain ⟨z,hz,hf⟩ := ram_ratio e h2 hp (dvd_refl _) ha
    obtain ⟨w,hw,hn,hh⟩ := ram_tangent e h2 hp (dvd_refl _) hz hf
    have hu : ‖w‖ = 1 := by
      have hk := congrArg norm hw
      rw [norm_pow,norm_pow,hz] at hk
      nlinarith [norm_nonneg w]
    obtain ⟨u,rfl⟩ := integral hu.le
    exact ⟨_,hu,by rwa [hw],hn,hh⟩
  rw [zPick,dite_eq_left he]
  exact he.choose_spec

def rootPick (r : ZMod a) : ZMod a := if h : ∃ u : ZMod a, u^2 = r then h.choose else 0

lemma orient {z x : ℤ_[a]} {r : ZMod a} (hz : PadicInt.toZMod z ≠ 0)
    (he : PadicInt.toZMod x ^ 2 = PadicInt.toZMod z ^ 2 * r) :
    ∃ v : ℤ_[a], (v:ℚ_[a])^2 = (x:ℚ_[a])^2 ∧
      PadicInt.toZMod v = PadicInt.toZMod z * rootPick r := by
  have ht : ∃ u : ZMod a, u^2 = r :=
    ⟨_,show (PadicInt.toZMod x / PadicInt.toZMod z)^2 = r by rw [div_pow,he]; field_simp⟩
  have hu : rootPick r ^ 2 = r := by rw [rootPick,dite_eq_left ht]; exact ht.choose_spec
  rw [←hu,←mul_pow] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact ⟨x,rfl,h⟩
  · exact ⟨-x,by rw [PadicInt.coe_neg,neg_sq],by rw [map_neg,h,neg_neg]⟩

#print axioms base_at
#print axioms orient
end
end FourSelmer.Place
