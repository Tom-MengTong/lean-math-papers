import CVFormula

/-! Each local symbol product used in the arithmetic calculation comes
from a *single* proper projective point. The retained coordinate orders
are (y,z,x) for W and (z,y,x) for Y. -/
noncomputable section
namespace FourSelmer.Place.Cover
variable {A q p : ℕ} [Fact p.Prime] {U V : ℚ} {a c : Point A}

lemma hit_W (ha : a.N = U + V) (hc : c.N = U) (s : Site a c p) :
    Other.z.AtPrime (U:=U) (V:=V) (a:=(A:ℚ)) (b:=1) (c:=(A:ℚ))
      (Line.forward a ha) (Line.forward c hc) q p (s.symbol q) := by
  refine ⟨⟨s.w,s.u,s.v,s.t,?_,?_,?_⟩,?_⟩
  · simpa only [Rat.cast_one,Rat.cast_natCast,one_mul,hc] using s.right
  · have l := s.left
    have r := s.right
    rw [ha,Rat.cast_add] at l
    rw [hc] at r
    simp only [Rat.cast_natCast]
    linear_combination l - r
  · intro _ h i j; exact s.left_nz (by simp [Point.tangent,h,i,j])
  · dsimp only [Other.left,Other.right,Other.rhs]
    rw [Line.forward_eval,Line.forward_eval]
    exact ⟨s.left_nz,s.right_nz,rfl⟩

lemma hit_Y (ha : a.N = -(U+V)) (hc : c.N = -V) (s : Site a c p) :
    Other.y.AtPrime (U:=U) (V:=V) (a:=(A:ℚ)) (b:=(A:ℚ)) (c:=1)
      (Line.reverse a ha) (Line.reverse c hc) q p (s.symbol q) := by
  refine ⟨⟨s.w,s.v,s.u,s.t,?_,?_,?_⟩,?_⟩
  · have l := s.left
    have r := s.right
    rw [ha,Rat.cast_neg,Rat.cast_add] at l
    rw [hc,Rat.cast_neg] at r
    simp only [Rat.cast_natCast]
    linear_combination r - l
  · have r := s.right
    rw [hc,Rat.cast_neg] at r
    simp only [Rat.cast_one,Rat.cast_natCast,one_mul]
    linear_combination -r
  · intro _ h i j; exact s.left_nz (by simp [Point.tangent,h,i,j])
  · dsimp only [Other.left,Other.right,Other.rhs]
    rw [Line.reverse_eval,Line.reverse_eval]
    exact ⟨s.left_nz,s.right_nz,rfl⟩

lemma hit_mixed (h : A ≠ 0) (ha : a.N = U+V) (s : MSite a V p) :
    Other.y.AtPrime (U:=U) (V:=V) (a:=(A:ℚ)) (b:=1) (c:=(A:ℚ))
      (Line.forward a ha) (Line.diagonal h V) q p (s.symbol q) := by
  refine ⟨⟨s.x,s.y,s.z,s.t,?_,?_,?_⟩,?_⟩
  · have l := s.first
    rw [ha,Rat.cast_add] at l
    simp only [Rat.cast_one,Rat.cast_natCast,one_mul]
    linear_combination l - s.second
  · simpa only [Rat.cast_natCast,←mul_sub] using s.second
  · intro j _ k _; exact s.sep (by rw [j,k,sub_zero])
  · dsimp only [Other.left,Other.right,Other.rhs]
    rw [Line.forward_eval,Line.diagonal_eval]
    exact ⟨s.nz,s.sep,rfl⟩

#print axioms hit_W
#print axioms hit_Y
#print axioms hit_mixed
end FourSelmer.Place.Cover
