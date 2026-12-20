module

public import CasselsArithmetic.GeometricSupport
public import CasselsArithmetic.IllustrationPairs

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti
namespace Geometric
local notation "Q" => AlgebraicClosure ℚ
set_option maxHeartbeats 370000

/-- Different positions give geometrically nonisogenous targets,
even if the two positive twisting parameters are chosen separately. -/
def Distinct (rs : List Row) : Prop :=
  ∀ i j : Index rs, i ≠ j → ∀ D E : ℕ, 0 < D → 0 < E →
    IsEmpty (Isogeny ((target (rs.get i) D)⁄Q).toAffine ((target (rs.get j) E)⁄Q).toAffine)

theorem distinct {rs : List Row} {d : ℕ} (h : ∀ r ∈ rs, Certified r d)
    (n : (rs.map Row.bad).Nodup) : Distinct rs := by
  intro i j ij D E ds es
  constructor
  intro φ
  have e := support (h _ (List.get_mem rs i)) (h _ (List.get_mem rs j)) ds es φ
  let m (k : Index rs) : Fin (rs.map Row.bad).length := ⟨k.val,by simp⟩
  have t (k : Index rs) : (rs.map Row.bad).get (m k) = (rs.get k).bad := by
    simp [List.get_eq_getElem,m]
  have p : m i = m j := n.injective_get ((t i).trans (e.trans (t j).symm))
  have eq := congrArg Fin.val p
  exact ij (Fin.ext eq)

theorem first : Distinct Examples.first :=
  distinct Illustration.data_one.good (distinct_support Illustration.data_one.good (by decide))

theorem second : Distinct Examples.second :=
  distinct Illustration.data_two.good (distinct_support Illustration.data_two.good (by decide))

theorem forty_two : Distinct L42.rows :=
  distinct L42.certificate.parameters L42.certificate.distinct

theorem seventy_six : Distinct L76.rows :=
  distinct L76.certificate.parameters L76.certificate.distinct

end Geometric
end
end CasselsRelations.Arith
