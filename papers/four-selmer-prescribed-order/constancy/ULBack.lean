import EVGeometry

/-! Reverse the splice at a completely arbitrary proper point,
without changing either tangent reading. -/
noncomputable section
namespace FourSelmer.Place.Cover
variable {A q p : ℕ} [Fact p.Prime] {U V : ℚ} {a c : Point A} {b : ℂ}

lemma back_W (ha : a.N = U + V) (hc : c.N = U)
    (h : Other.z.AtPrime (U:=U) (V:=V) (a:=(A:ℚ)) (b:=1) (c:=(A:ℚ))
      (Line.forward a ha) (Line.forward c hc) q p b) :
    ∃ s : Site a c p, s.symbol q = b := by
  obtain ⟨s,h⟩ := h
  dsimp only [Other.left,Other.right,Other.rhs] at h
  rw [Line.forward_eval,Line.forward_eval] at h
  refine ⟨⟨s.y,s.z,s.x,s.t,?_,?_,h.1,h.2.1⟩,h.2.2⟩
  · simpa only [ha,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,one_mul] using s.outer
  simpa only [hc,Rat.cast_one,Rat.cast_natCast,one_mul] using s.left

lemma back_Y (ha : a.N = -(U+V)) (hc : c.N = -V)
    (h : Other.y.AtPrime (U:=U) (V:=V) (a:=(A:ℚ)) (b:=(A:ℚ)) (c:=1)
      (Line.reverse a ha) (Line.reverse c hc) q p b) :
    ∃ s : Site a c p, s.symbol q = b := by
  obtain ⟨s,h⟩ := h
  dsimp only [Other.left,Other.right,Other.rhs] at h
  rw [Line.reverse_eval,Line.reverse_eval] at h
  refine ⟨⟨s.z,s.y,s.x,s.t,?_,?_,h.1,h.2.1⟩,h.2.2⟩
  · have e := s.outer
    simp only [ha,Rat.cast_add,Rat.cast_neg,Rat.cast_one,Rat.cast_natCast,one_mul] at e ⊢
    linear_combination -e
  have e := s.right
  simp only [hc,Rat.cast_neg,Rat.cast_one,Rat.cast_natCast,one_mul] at e ⊢
  linear_combination -e

lemma back_mixed (hA : A ≠ 0) (ha : a.N = U+V)
    (h : Other.y.AtPrime (U:=U) (V:=V) (a:=(A:ℚ)) (b:=1) (c:=(A:ℚ))
      (Line.forward a ha) (Line.diagonal hA V) q p b) :
    ∃ s : MSite a V p, s.symbol q = b := by
  obtain ⟨s,h⟩ := h
  dsimp only [Other.left,Other.right,Other.rhs] at h
  rw [Line.forward_eval,Line.diagonal_eval] at h
  refine ⟨⟨s.x,s.y,s.z,s.t,?_,?_,h.1,h.2.1⟩,h.2.2⟩
  · simpa only [ha,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,one_mul] using s.outer
  simpa only [Rat.cast_natCast,←mul_sub] using s.right

#print axioms back_W
#print axioms back_Y
#print axioms back_mixed
end FourSelmer.Place.Cover
