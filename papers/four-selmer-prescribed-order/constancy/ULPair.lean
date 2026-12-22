import ULMax

/-! After factoring the conics at a split prime, retain just the
Hilbert symbol of a larger factor, allowing ties. This works for
points at infinity as well. -/
noncomputable section
namespace FourSelmer.Place.Constancy
variable {p : ℕ} [Fact p.Prime] {x y d e u t b : ℚ_[p]} {v w k : ℂ}

def Level (d e b : ℚ_[p]) : Prop :=
  ‖d‖ = ‖e‖ ∧ (‖b‖ = 1 ∨ ∃ A : ℕ, Squarefree A ∧ p ∣ A ∧ ‖d/A‖ = 1)

def Leader (u d t b : ℚ_[p]) (v : ℂ) : Prop :=
  ∃ x y : ℚ_[p], x+y = u ∧ x*y = d*t^2 ∧ x ≠ 0 ∧ ‖y‖ ≤ ‖x‖ ∧ v = H p x b

lemma Leader.compare (hp : p ≠ 2) (hb : b ≠ 0) (s : Level d e b)
    (f : Leader u d t b v) (g : Leader u e t b w) : v = w := by
  obtain ⟨x,y,h₁,h₂,h₃,h₄,rfl⟩ := f
  obtain ⟨z,r,g₁,g₂,g₃,g₄,rfl⟩ := g
  refine large hp hb g₃ h₄ g₄ (h₁.trans g₁.symm) ?_ ?_
  · rw [h₂,g₂,norm_mul,norm_mul,s.1]
  rcases s.2 with h|⟨A,ha,hd,h⟩
  · exact .inl h
  have he : ‖e/A‖ = 1 := by rw [norm_div,←s.1,←norm_div,h]
  exact .inr ⟨strict_of_ram ha hd h h₃ h₄ h₂,strict_of_ram ha hd he g₃ g₄ g₂⟩

lemma extract (h : x ≠ 0 ∨ y ≠ 0) (h₁ : x+y = u) (h₂ : x*y = d*t^2)
    (fx : x ≠ 0 → v = k * H p x b) (fy : y ≠ 0 → v = k * H p y b) :
    ∃ c, Leader u d t b c ∧ v = k*c := by
  rcases le_total ‖x‖ ‖y‖ with a|a
  · have hn : y ≠ 0 := h.elim (fun hx => norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le a)) id
    exact ⟨_,⟨y,x,(add_comm _ _).trans h₁,(mul_comm _ _).trans h₂,hn,a,rfl⟩,fy hn⟩
  have hn : x ≠ 0 := h.elim id (fun hy => norm_pos_iff.mp ((norm_pos_iff.mpr hy).trans_le a))
  exact ⟨_,⟨x,y,h₁,h₂,hn,a,rfl⟩,fx hn⟩

lemma cancel (hp : p ≠ 2) (hb : b ≠ 0) (s : Level d e b)
    {k' : ℂ} (f : ∃ c, Leader u d t b c ∧ v = k*c)
    (g : ∃ c, Leader u e t b c ∧ w = k'*c) : v*w = k*k' := by
  obtain ⟨c,hc,rfl⟩ := f
  obtain ⟨c',hc',rfl⟩ := g
  rw [mul_mul_mul_comm,Leader.compare hp hb s hc hc']
  obtain ⟨x,_,_,_,hn,_,rfl⟩ := hc'
  rw [H_self hn hb,mul_one]

lemma negate (h : H p (-1) b = 1) (x : ℚ_[p]) : H p (-x) b = H p x b := by
  rw [←neg_one_mul x,H_mul,h,one_mul]

lemma Level.minus (s : Level d e b) : Level (-d) (-e) b := by
  simpa only [Level,norm_neg,neg_div] using s

#print axioms Leader.compare
#print axioms cancel
end FourSelmer.Place.Constancy
