import PXSymbol

/-! An elementary norm identity, including both exceptional roots.
For u=x-e₀ and v=x-e₁ the right argument is v*(e₂-e₁). -/
noncomputable section
open TauCeti CasselsRelations.Arith FourSelmer.Flip
namespace FourSelmer.Signed
variable {K : Type} [Field K] [CharZero K]

open Classical
omit [CharZero K] in
theorem norm_identity (a b x y : K) (h : y^2 = x*(x-a)*(x-b))
    (u v c : Kˣ)
    (e : (u:K) = if x = 0 then a*b else x)
    (f : (v:K) = if x = a then a*(a-b) else x-a)
    (g : (c:K) = b-a) :
    hilbertSymbol u (v*c) = 1 := by
  rw [hilbertSymbol_eq_one_iff,Units.val_mul,e,f,g]
  by_cases p : x = 0
  · subst x
    rw [ite_eq_left rfl]
    have n : a ≠ 0 := by
      intro d
      apply u.ne_zero
      rw [e,ite_eq_left rfl,d,zero_mul]
    rw [ite_eq_right (Ne.symm n)]
    exact ⟨-a,1,by ring⟩
  rw [ite_eq_right p]
  by_cases r : x = a
  · subst x
    rw [ite_eq_left rfl]
    exact ⟨0,b-a,by ring⟩
  rw [ite_eq_right r]
  refine ⟨x-a,y/x,?_⟩
  field_simp
  rw [h]
  ring

theorem read_norm (add : ∀ s t u : ScalarH K, pairBit (s+t) u = pairBit s u + pairBit t u)
    (u v c : Kˣ) (h : hilbertSymbol u (v*c) = 1) :
    pairBit (value u) (value v) = pairBit (value u) (value c) := by
  have m := (read_zero u (v*c)).mpr h
  rw [v_mul,pair_comm,add,pair_comm (value v),pair_comm (value c)] at m
  exact add_right_cancel (m.trans (CharTwo.add_self_eq_zero _).symm)

#print axioms norm_identity
#print axioms read_norm
end FourSelmer.Signed
