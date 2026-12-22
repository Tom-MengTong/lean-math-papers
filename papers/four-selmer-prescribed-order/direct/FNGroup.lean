import FNFinite
import CurveValidity

/-! Actual group structure on every row, including the discarded rows.
The unlabelled elementary divisors do not need a pairing or a finite
generation hypothesis. The parity assertion uses only RadicalInput. -/
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
open FourSelmer.Sample FourSelmer.GroupType
namespace FourSelmer.Pick
variable {p d : ℕ} {l k : ℤ}

theorem RowSize.finite_two (s : RowSize l k p d) (ν : Bool)
    (τ : QFinPlaces) (σ : QRealPlace) : Finite (Two (model ν l k p d) τ σ) := by
  have := s.nonsingular ν
  obtain ⟨hd,hp,hm⟩ := s.shifts ν
  exact Pick.finite_two τ σ hd hp hm (s.sum ν)

def Structured (x : Row) : Prop :=
  x.j ≤ x.r ∧ Nat.card x.S₂ = 2^(x.r+2) ∧
  Nonempty (x.S₄ ≃+ shape (x.r+2-x.j) x.j)

theorem RowSize.structured (s : RowSize l k p d) (ν : Bool)
    (τ : QFinPlaces) (σ : QRealPlace) :
    Structured (realRow (rational τ σ) ν l k p d) ∧
    (Tier.RadicalInput (model ν l k p d) τ (fun _ : Unit => σ) →
      (realRow (rational τ σ) ν l k p d).j % 2 = (realRow (rational τ σ) ν l k p d).r % 2) := by
  have he := s.nonsingular ν
  let W := model ν l k p d
  let y := Tier.sampleRow W τ (fun _ : Unit => σ)
  have e : realRow (rational τ σ) ν l k p d = y := by
    simp only [realRow,dite_eq_left he]
    rfl
  rw [e]
  obtain ⟨r,j,hjr,hr,hj,hg⟩ := Tier.some_type W τ (fun _ : Unit => σ)
    (by norm_num) (by norm_num) (s.image ν) (s.finite_two ν τ σ)
  have er : y.r = r := by
    change Nat.log 2 (Nat.card (Two W τ σ)) - 2 = r
    rw [hr,Nat.log_pow (by decide : 1 < 2)]
    omega
  have ej : y.j = j := double_index y.exponent hg
  unfold Structured
  rw [er,ej]
  exact ⟨⟨hjr,hr,hg⟩,fun h => Tier.parity_of_radical W τ (fun _ : Unit => σ) h hr hj⟩

theorem RowSize.valid_of_fg (s : RowSize l k p d) (ν : Bool)
    (τ : QFinPlaces) (σ : QRealPlace)
    (hfg : AddGroup.FG (model ν l k p d).toAffine.Point) :
    (realRow (rational τ σ) ν l k p d).valid :=
  s.valid ν _ hfg (s.finite_two ν τ σ)

#print axioms RowSize.structured
#print axioms RowSize.valid_of_fg
end FourSelmer.Pick
