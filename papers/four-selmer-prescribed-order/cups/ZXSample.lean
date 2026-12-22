import ZXChart
import ZVLine

/-! Transport one projective point to the two-cover. The sign of x
in the mixed chart is fixed here, before using any Hilbert identities. -/
noncomputable section
open TauCeti
namespace FourSelmer.Bridge
open FourSelmer.Place
variable {A p : ℕ} [Fact p.Prime] {s m n : SeparableClosure ℚ_[p]}
local notation "K" => ℚ_[p]
local notation "L" => SeparableClosure K
local notation "φ" => algebraMap K L

theorem to_line (a : Point A) (q : s^2 = A) (l : (a.N:L) = m) (u v t : K) :
    tangent s m a.x a.y (φ u) (φ v) (φ t) = φ (a.tangent u v t) := by
  rw [tangent,q,←l,Point.tangent]
  simp only [map_sub,map_mul,map_ratCast,map_natCast]

theorem Chart.sample {u v w t : K} {r k : ℚ} (f : Chart s u v w t)
    (q : s^2 = A) (l : (r:L) = m) (j : (k:L) = n)
    (i : u^2 - A*v^2 = r*t^2) (b : u^2 - A*w^2 = k*t^2) :
    SamplePoint s m n (φ u) (φ v) (φ w) (φ t) := by
  refine ⟨fun g => g.commutes _,fun g => g.commutes _,fun g => g.commutes _,?_,?_,?_⟩
  · have h := congrArg (φ) i
    rw [map_sub,map_pow,map_mul,map_natCast,map_pow,map_mul,map_ratCast,map_pow,l] at h
    rw [q];exact h
  · have h := congrArg (φ) b
    rw [map_sub,map_pow,map_mul,map_natCast,map_pow,map_mul,map_ratCast,map_pow,j] at h
    rw [q];exact h
  rcases f with rfl | ⟨rfl,y,rfl,rfl⟩
  · exact Or.inl (map_one _)
  exact Or.inr ⟨map_zero _,y,map_one _,map_one _⟩

theorem mixed_eq {a : Point A} {R : ℚ} (f : MSite a R p) :
    f.y^2 - A*(-f.x)^2 = (↑(a.N-R):K)*f.t^2 := by
  rw [neg_sq,Rat.cast_sub]
  linear_combination f.first - f.second

#print axioms to_line
#print axioms Chart.sample
#print axioms mixed_eq
end FourSelmer.Bridge
