module

public import TauCeti.NumberTheory.LocalField.Padic

@[expose] public section
namespace CasselsRelations.Arith
open Classical
noncomputable section
open TauCeti
namespace Geometric
open ValuativeRel
variable {p : ℕ} [Fact p.Prime] {n d : ℤ} {x : ℚ_[p]}
local notation "R" => 𝒪[ℚ_[p]]

theorem regular (e : d * x = n) (h : ¬(p : ℤ) ∣ d) :
    IsLocalization.IsInteger R x := by
  obtain ⟨a,ha⟩ := (Padic.isUnit_intCast_integerRing h).exists_left_inv
  refine ⟨a * n,?_⟩
  rw [map_mul,map_intCast,← e,← mul_assoc,← map_intCast (algebraMap R ℚ_[p]),
      ← map_mul,ha,map_one,one_mul]

theorem pole (e : d * x = n) (h : (p : ℤ) ∣ d) (g : ¬(p : ℤ) ∣ n) :
    ¬ IsLocalization.IsInteger R x := by
  rintro ⟨u,rfl⟩
  have f : (d : R) * u = (n : R) := by
    apply FaithfulSMul.algebraMap_injective R ℚ_[p]
    rw [map_mul,map_intCast,map_intCast]
    exact e
  have v : (p : R) ∣ (n : R) := by
    rw [← f]
    apply dvd_mul_of_dvd_left
    obtain ⟨k,rfl⟩ := h
    exact ⟨(k:R),by rw [Int.cast_mul,Int.cast_natCast]⟩
  exact (Padic.irreducible_natCast_self p).not_isUnit
    (isUnit_of_dvd_unit v (Padic.isUnit_intCast_integerRing g))

end Geometric
end
end CasselsRelations.Arith
