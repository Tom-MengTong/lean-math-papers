module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer

@[expose] public section
/-! Multiplying a nonzero scalar by a square inside the actual
cohomological Kummer map. -/
namespace CasselsRelations.Arith
open TauCeti TauCeti.ContCohomology
noncomputable section
variable {K : Type} [Field K] [CharZero K]

theorem two_unit (K : Type) [Field K] [CharZero K] : IsUnit ((2 : ℕ) : K) :=
  isUnit_iff_ne_zero.mpr (by norm_num)

abbrev ScalarH (K : Type) [Field K] := H1 (AbsoluteGaloisGroup K) (KummerCoeff K 2)

def value (u : Kˣ) : ScalarH K :=
  Multiplicative.toAdd (TauCeti.kummerMap K 2 (two_unit K) u)

theorem value_factor {u : Kˣ} {z k : K} (h : (u:K) = z*k^2) :
    ∃ v : Kˣ, (v:K) = z ∧ value u = value v := by
  have ne : z*k^2 ≠ 0 := h ▸ u.ne_zero
  have hz : z ≠ 0 := left_ne_zero_of_mul ne
  have hk : k ≠ 0 := fun e => ne (by simp [e])
  let v := Units.mk0 z hz
  let t := Units.mk0 k hk
  have eq : u = v*t^2 := Units.ext (by simpa [v,t] using h)
  have ht := (kummerMap_eq_one_iff (two_unit K) (t^2)).mpr ⟨t,rfl⟩
  refine ⟨v,rfl,?_⟩
  unfold value
  rw [eq,map_mul,ht,mul_one]

theorem value_five_ne {v : ℚˣ} (h : (v:ℚ) = 5) : value v ≠ 0 := by
  intro e
  have he : TauCeti.kummerMap ℚ 2 (two_unit ℚ) v = 1 :=
    congrArg Multiplicative.ofAdd e
  obtain ⟨b,hb⟩ := (kummerMap_eq_one_iff (two_unit ℚ) v).mp he
  have sq5 : IsSquare ((↑(5:ℕ)):ℚ) := by
    refine ⟨(b:ℚ),?_⟩
    rw [← sq,← Units.val_pow_eq_pow_val,hb,h]
    norm_num
  obtain ⟨n,hn⟩ := Rat.isSquare_natCast_iff.mp sq5
  by_cases h3 : n < 3
  · nlinarith
  · nlinarith

end
end CasselsRelations.Arith
