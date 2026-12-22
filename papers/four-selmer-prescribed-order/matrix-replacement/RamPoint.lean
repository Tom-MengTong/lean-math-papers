import RamNorm
import NormElem

/-! Choose the sign of the local root independently for each of the two
projected conics. The common coordinate at this place is zero. -/
noncomputable section
namespace FourSelmer.Place
variable {p A : ℕ} [Fact p.Prime] {x : ℚ_[p]} {u v : ℤ_[p]}

lemma ram_mod (ha : Squarefree A) (hd : p ∣ A)
    (he : x^2 = A*((u:ℚ_[p])^2 - (v:ℚ_[p])^2)) :
    PadicInt.toZMod u ^ 2 = PadicInt.toZMod v ^ 2 := by
  by_contra ht
  simp only [←map_pow] at ht
  have h := unit_sub ht
  rw [PadicInt.coe_pow,PadicInt.coe_pow] at h
  exact ram_no_unit ha hd he h

lemma ram_root (a : Point A) (ha : Squarefree A) (hd : p ∣ A)
    {z : ℚ_[p]} (hz : ‖z‖ = 1) (e : (a.N:ℚ_[p]) = -(A:ℚ_[p])*z^2) :
    ∃ u v : ℤ_[p], (u:ℚ_[p]) = a.y ∧ (v:ℚ_[p])^2 = z^2 ∧
      ‖(v:ℚ_[p])‖ = 1 ∧ PadicInt.toZMod v = -PadicInt.toZMod u := by
  have ex : (a.x:ℚ_[p])^2 = A*((a.y:ℚ_[p])^2-z^2) := by
    unfold Point.N at e
    push_cast at e
    linear_combination e
  obtain ⟨u,hu⟩ := integral (ram_bound ha hd hz ex).le
  obtain ⟨v,rfl⟩ := integral hz.le
  rw [←hu] at ex
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ram_mod ha hd ex) with h|h
  · exact ⟨u,-v,hu,by rw [PadicInt.coe_neg,neg_sq],by rwa [PadicInt.coe_neg,norm_neg],
      by rw [map_neg,h]⟩
  · exact ⟨u,v,hu,rfl,hz,by rw [h,neg_neg]⟩

#print axioms ram_root
end FourSelmer.Place
