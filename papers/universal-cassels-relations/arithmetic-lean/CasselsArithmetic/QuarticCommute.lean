module

public import CasselsArithmetic.QuarticCenter

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Quartic
variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {E : WeierstrassCurve F}
  (a : E.a₁ = 0) (b : E.a₃ = 0)
local notation "Pt" => E.toAffine.Point
local notation "NS" => E.toAffine.Nonsingular
set_option maxHeartbeats 1500000

include a b in
theorem commutator (U X : Pt) (e : U+U = 0) (h : (4:ℕ) • X=0) :
    weight E U X =
      if U=0 ∨ X+X=0 ∨ U=X+X then weight E X U else -weight E X U := by
  rcases XWeight.torsion_cases a b U e with rfl|⟨u,hu,rfl⟩
  · rw [trivial,origin,ite_eq_left (Or.inl rfl)]
  rw [twice a b e]
  by_cases hh : X+X = 0
  · rw [ite_eq_left (Or.inr (Or.inl hh)),twice a b hh]
    rcases XWeight.torsion_cases a b X hh with rfl|⟨v,hv,rfl⟩
    · rfl
    by_cases eq : v = u
    · subst v;rfl
    rw [XWeight.weight,XWeight.weight,XWeight.den,XWeight.den,
      ite_eq_right eq,ite_eq_right (Ne.symm eq)]
    ring
  rcases X with _|⟨r,s,p⟩
  · exact (hh (zero_add 0)).elim
  have hs : s ≠ 0 := by
    intro f
    apply hh
    rw [add_eq_zero_iff_eq_neg,Point.neg_some,Point.some.injEq]
    simp [negY,a,b,f]
  obtain ⟨t,ht,k,ne,w,hc⟩ := four_params a b p hs (fourth h)
  have ur : u ≠ r := by
    rintro rfl
    exact hs (XWeight.root_y b a hu p)
  rw [weight,ite_eq_right hs,k,abscissa,XWeight.weight,XWeight.den,
    ite_eq_right (Ne.symm ur),ite_eq_right (show ¬(u=r ∧ (0:F) = -s) from fun z => ur z.1)]
  by_cases z : u = t
  · subst u
    rw [ite_eq_left (Or.inr (Or.inr rfl)),plus]
    ring
  have g := curve a b ht w hc hu
  have zero : ((u-t)-(r-t))^2 + (s/(r-t))^2*(u-t) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr z)
    linear_combination -g
  rw [ite_eq_right (fun hj => by
    rcases hj with j|j|j
    · exact Point.some_ne_zero _ j
    · exact Point.some_ne_zero _ j
    · exact z (Point.some.inj j).1),plus]
  linear_combination 2*zero

end Quartic
end
end CasselsRelations.Arith
