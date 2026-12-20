module

public import CasselsArithmetic.SelmerCoordinates

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {J : Type} [Fintype J] {q g : J → ℕ} {D : ℕ}

theorem scalar_add (q : J → ℕ) (a b : F) (w v : J → F) :
    IsSquare (scalar q (a+b) 0 (w+v) * (scalar q a 0 w * scalar q b 0 v)) := by
  have sq : IsSquare (mag q 0 (w+v) * (mag q 0 w * mag q 0 v)) := by
    simp only [mag,ite_true,one_mul,← Finset.prod_mul_distrib]
    apply Finset.isSquare_prod
    intro i _
    rw [Pi.add_apply]
    rcases binary (w i) with e|e <;> rcases binary (v i) with h|h <;>
      simp [e,h,show (1:F)+1 = 0 by decide,IsSquare] <;>
      first | exact ⟨1,rfl⟩ | exact ⟨q i,rfl⟩
  unfold scalar
  rw [sign_add]
  have m := sq.map (Int.ofNatHom)
  change IsSquare (↑(mag q 0 (w+v) * (mag q 0 w * mag q 0 v)) : ℤ) at m
  push_cast at m
  convert (show IsSquare ((sign a*sign b)*(sign a*sign b)) from ⟨_,rfl⟩).mul m using 1
  ring

/-- A representative with a nonempty split support cannot be in either
of the two classes killed upon removing the marked point. -/
theorem support_zero (s : SplitData D q g) (a : F) (w : J → F)
    {u v : ℚˣ} (hu : (u:ℚ) = scalar q a 0 w) (hv : (v:ℚ) = 1 ∨ (v:ℚ) = 5)
    (e : value u = value v) : w = 0 := by
  funext i
  change w i = 0
  by_contra h
  let _ : Fact (q i).Prime := ⟨s.pr i⟩
  have t := ((value_eq_square _ _).mp e).map (algebraMap ℚ ℚ_[q i])
  have c : (q i).Coprime 5 := (s.pr i).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (s.large i))
  have m : ‖algebraMap ℚ ℚ_[q i] (v:ℚ)‖ = 1 := by
    rcases hv with j|j
    · rw [j,map_one,norm_one]
    · rw [j,map_ofNat]
      exact_mod_cast nat_norm c
  apply no_square_norm (p := q i) _ t
  rw [map_mul,hu,map_intCast,norm_mul,m,mul_one,s.norm_rep,ite_eq_right h]

end
end CasselsRelations.Arith
