module

public import CasselsArithmetic.Models
public import CasselsArithmetic.Translation

@[expose] public section
namespace CasselsRelations.Arith
open Classical
noncomputable section

variable {K : Type} [Field K]

/-- The normalized lift of x ↦ b/x, for u² = b. -/
def lineFlip (u : K) (v : K × K) : K × K := (u*v.2,v.1/u)

theorem lineFlip_sq (u : K) (hu : u ≠ 0) (v : K × K) :
    lineFlip u (lineFlip u v) = v := by
  ext <;> simp [lineFlip,hu]
  field_simp

theorem lineFlip_chart (u b : K) (e : u^2 = b) (x : K) :
    (lineFlip u (x,1)).1 / (lineFlip u (x,1)).2 = b / x := by
  simp [lineFlip,← e,div_div_eq_mul_div,sq]

def lineLift (u : K) (a : Bool) (v : K × K) := if a then lineFlip u v else v

/-- The scalar multiplier of the normalized lifts is the cup sign.
Here a,b are the character bits at σ and τ. Applying σ to the second
lift replaces u by σ(u). -/
theorem lineLift_cup (u : K) (hu : u ≠ 0) (σ : K ≃+* K)
    (fixed : σ (u^2) = u^2) (a b : Bool) (v : K × K) :
    lineLift u a (lineLift (σ u) b v) =
      (if b then σ u / u else (1:K)) • lineLift u (a ^^ b) v := by
  rw [map_pow] at fixed
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp fixed with e|e
  · cases a <;> cases b <;> simp [lineLift,e,hu,lineFlip_sq]
  · cases a <;> cases b <;> simp [lineLift,e,hu,lineFlip,Prod.ext_iff, div_neg_eq_neg_div]
    field_simp
    trivial

theorem lineLift_five [CharZero K] (r : Row) (D : ℕ) (g : K) (hg : g^2 = 5) :
    (g * (4 * (r.N.natAbs : K) * D))^2 =
      algebraMap ℚ K (coeffT r D) := by
  simp only [coeffT,map_mul,map_ofNat,map_pow,map_natCast]
  rw [mul_pow,hg,mul_pow,mul_assoc]

theorem lineLift_ratio (g k : K) (hg : g ≠ 0) (hk : k ≠ 0)
    (σ : K ≃+* K) (e : σ k = k) :
    σ (g*k) / (g*k) = σ g / g := by
  rw [map_mul,e]
  field_simp

end
end CasselsRelations.Arith
