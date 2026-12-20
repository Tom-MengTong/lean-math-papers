module

public import CasselsArithmetic.TraceCriteria
public import CasselsArithmetic.ResiduePairPrimes

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace UpperEntry
open Primes CasselsRelations.Frame
variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ
open Delta Mixed
local notation "X" => Xcurve r D
local notation "Y" => Xcurve s D

def R (D : ℕ) (g : Closure) := radU D g * radV D g

include hg in
theorem rn (p : 0 < D) : R D g ≠ 0 := by
  have u : (D:Closure) ≠ 0 := by exact_mod_cast p.ne'
  have v : g ≠ 0 := by intro a;rw [a] at hg;norm_num at hg
  have e : 10 + 2*g ≠ 0 := by
    intro i
    have f : g = -5 := by linear_combination i/2
    rw [f] at hg;norm_num at hg
  intro t
  exact mul_ne_zero (mul_ne_zero u e)
    (mul_ne_zero (mul_ne_zero (by norm_num : (4:Closure) ≠ 0) v) u)
    (by rw [← radU_sq,← radV_sq,← mul_pow,← R,t]; simp)

theorem signs {σ : G} (e : σ g = g) (f : σ (R D g) = R D g) (p : 0 < D)
    (hg : g^2 = 5) :
    (σ (radU D g) = radU D g ∧ σ (radV D g) = radV D g) ∨
    (σ (radU D g) = -radU D g ∧ σ (radV D g) = -radV D g) := by
  have a := signU σ D g
  have b := signV σ D g
  rw [e] at a b
  have n : -(R D g) ≠ R D g := by
    intro k
    exact mul_ne_zero (by norm_num : (2:Closure) ≠ 0) (rn hg p) (by linear_combination -k)
  rcases a with a|a <;> rcases b with b|b
  · exact .inl ⟨a,b⟩
  · exact (n (by simpa [R,a,b] using f)).elim
  · exact (n (by simpa [R,a,b] using f)).elim
  · exact .inr ⟨a,b⟩

theorem stable {σ : G} (e : σ g = g) (f : σ (R D g) = R D g) :
    ∃ d, σ • (rad_data h hg).lift4 = signed d (rad_data h hg).lift4 := by
  rcases signs e f h.d hg with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨0, (rad_data h hg).lift4_map (rad_data h hg) σ
      (by simp [first,a,e]) (by simp [second,b])⟩
  refine ⟨1,?_⟩
  rw [(rad_data h hg).lift4_map (rad_data h hg).both σ
    (by simp [first,a,e]) (by simp [second,b]), (rad_data h hg).lift4_neg]
  simp [signed]

omit [(Xcurve r D).IsElliptic] in
theorem offset :
    first r D g * (first r D g + second r D g) - (first r D g)^2 =
      Z r g * r.W * R D g := by unfold first second Z R;ring

end UpperEntry
end
end CasselsRelations.Arith
