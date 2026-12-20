module

public import CasselsArithmetic.FourAction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

open TauCeti
variable {r s : Row} {D : ℕ} {g : Closure}
variable [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
variable (h : Good r D) (k : Good s D) (hg : g^2 = 5)

/-- The comparison is defined on the actual torsion coefficient groups. -/
def matchFour (h : Good r D) (k : Good s D) (hg : g^2 = 5) : (Xcurve r D).TorsionCoeff 4 ≃+ (Xcurve s D).TorsionCoeff 4 :=
  (markedBasis h hg).compare (markedBasis k hg)

theorem matchFirst :
    matchFour h k hg (rad_data h hg).lift4 = (rad_data k hg).lift4 :=
  Frame4.compare_x _ _

theorem matchSecond :
    matchFour h k hg (rad_data h (opposite_label hg)).lift4 =
      (rad_data k (opposite_label hg)).lift4 :=
  Frame4.compare_y _ _

theorem matchMarked :
    matchFour h k hg (marked4 (-2*coeffA r D) (coeffT r D)) =
      marked4 (-2*coeffA s D) (coeffT s D) := by
  rw [← sum_marked h hg,← sum_marked k hg,map_add,map_add,map_add,matchFirst,matchSecond]

theorem matchBoth {j : Closure} (hj : j^2 = 5) :
    matchFour h k hg (rad_data h hj).lift4 = (rad_data k hj).lift4 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans hg.symm) with rfl|rfl
  · exact matchFirst _ _ _
  · exact matchSecond _ _ _

theorem match_action (σ : AbsoluteGaloisGroup ℚ) (P : (Xcurve r D).TorsionCoeff 4) :
    matchFour h k hg (σ • P) = σ • matchFour h k hg P :=
  (markedBasis h hg).compare_action (markedBasis k hg) σ
    (transport_lift h k hg σ _ (matchMarked h k hg) (matchBoth h k hg (mapped_label hg σ)))
    (transport_lift h k (opposite_label hg) σ _ (matchMarked h k hg) (matchBoth h k hg (mapped_label (opposite_label hg) σ))) P

/-- A half of T. Its Galois difference is the cocycle representing the
Kummer class of T. -/
def halfT (h : Good r D) (hg : g^2 = 5) : (Xcurve r D).TorsionCoeff 4 :=
  (rad_data h hg).lift4 + (rad_data h (opposite_label hg)).lift4

theorem double_halfT : halfT h hg + halfT h hg = marked4 (-2*coeffA r D) (coeffT r D) := by
  rw [halfT,← sum_marked h hg]
  abel

theorem match_halfT : matchFour h k hg (halfT h hg) = halfT k hg := by
  rw [halfT,halfT,map_add,matchFirst,matchSecond]

theorem match_cocycle (σ : AbsoluteGaloisGroup ℚ) :
    matchFour h k hg (σ • halfT h hg - halfT h hg) = σ • halfT k hg - halfT k hg := by
  rw [map_sub,match_action,match_halfT]

theorem common_four :
    ∃ f : (Xcurve r D).TorsionCoeff 4 ≃+ (Xcurve s D).TorsionCoeff 4,
      (∀ (σ : AbsoluteGaloisGroup ℚ) P, f (σ • P) = σ • f P) ∧
      f (marked4 (-2*coeffA r D) (coeffT r D)) = marked4 (-2*coeffA s D) (coeffT s D) ∧
      ∀ (j : Closure) (hj : j^2 = 5), f (rad_data h hj).lift4 = (rad_data k hj).lift4 := by
  obtain ⟨j,hj⟩ := IsAlgClosed.exists_pow_nat_eq (5:Closure) (show 0 < 2 by decide)
  exact ⟨matchFour h k hj, match_action h k hj, matchMarked h k hj, fun _ => matchBoth h k hj⟩

end
end CasselsRelations.Arith
