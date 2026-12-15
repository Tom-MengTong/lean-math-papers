module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
All quantities here are rational. The moment order is n + 1, D = 2^r, u = 2^(-t).
The signed correction E is *not* bounded by its absolute value.
-/
namespace CasselsMoments

def slope (u : ℚ) (j : ℕ) : ℚ := ∑ i ∈ Finset.range j, u ^ i

theorem secant {u x : ℚ} (hu : 0 ≤ u) (huX : u ≤ x) (hx : x ≤ 1) (j : ℕ) :
    x ^ j ≤ u ^ j + slope u j * (x-u) := by
  induction j with
  | zero => simp [slope]
  | succ j ih =>
    have hb : x ^ j ≤ 1 := pow_le_one₀ (hu.trans huX) hx
    have h := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr huX)
    have h' := mul_le_mul_of_nonneg_left ih hu
    unfold slope at *
    rw [geom_sum_succ, pow_succ, pow_succ]
    linarith only [h, h']

theorem slope_identity (u : ℚ) (j : ℕ) :
    slope u j * (1-u) = 1-u^j := by
  unfold slope
  linarith only [geom_sum_mul u j]

def signedTerm (n : ℕ) (D u Z E : ℚ) :=
  D ^ (n+1) * slope u (2*(n+1)) * Z^n * E

/-- The paper's secant inequality, including u = 1. -/
theorem signed_secant (n : ℕ) {Z Z' D S u E : ℚ}
    (hz : 0 < Z) (hz' : 0 ≤ Z') (hd : 0 ≤ D) (hu : 0 ≤ u)
    (lo : u * Z ≤ S) (hi : S ≤ Z) (block : Z' * Z ≤ D * S^2)
    (split : S = u * Z + (1-u) + E) :
    Z' ^ (n+1) ≤
      D ^ (n+1) * u ^ (2*(n+1)) * Z ^ (n+1) +
      D ^ (n+1) * (1-u ^ (2*(n+1))) * Z^n + signedTerm n D u Z E := by
  let x := S / Z
  have hs : u ≤ x := (le_div_iff₀ hz).mpr lo
  have hx : x ≤ 1 := (div_le_iff₀ hz).mpr (by simpa)
  have hmul : Z * x = S := by dsimp [x]; field_simp
  have hb : Z' ≤ D * Z * x^2 := by
    apply (mul_le_mul_iff_left₀ hz).mp
    calc
      Z' * Z ≤ D * S^2 := block
      _ = D * Z * x^2 * Z := by rw [← hmul]; ring
  have hdiff : Z * (x-u) = (1-u) + E := by linarith only [hmul, split]
  let j := 2*(n+1)
  calc
    Z' ^ (n+1) ≤ (D * Z * x^2) ^ (n+1) := pow_le_pow_left₀ hz' hb _
    _ = D ^ (n+1) * Z ^ (n+1) * x^j := by rw [mul_pow, mul_pow, ← pow_mul]
    _ ≤ D ^ (n+1) * Z ^ (n+1) * (u^j + slope u j * (x-u)) :=
      mul_le_mul_of_nonneg_left (secant hu hs hx j) (by positivity)
    _ = D ^ (n+1) * u^j * Z ^ (n+1) +
        D ^ (n+1) * Z^n * (slope u j * (Z * (x-u))) := by ring
    _ = _ := by
      rw [hdiff, mul_add (slope u j), slope_identity]
      unfold signedTerm
      dsimp [j]
      ring

/-- Split at 1/a. This is used only on the unsigned lower moment. -/
theorem lower_moment (n : ℕ) {a Z : ℚ} (ha : 0 < a) (hz : 0 ≤ Z) :
    Z^n ≤ a * Z^(n+1) + (a⁻¹)^n := by
  rcases le_total Z a⁻¹ with h | h
  · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ hz h n)
  · have h1 : 1 ≤ Z * a := (inv_le_iff_one_le_mul₀ ha).mp h
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hz n)
    rw [pow_succ]
    linarith only [h2, show 0 ≤ (a⁻¹)^n by positivity]

def mult (n : ℕ) (D u : ℚ) := 2 * D^(n+1) * u^(2*(n+1))
def cost (n : ℕ) (D u : ℚ) := D^(n+1) * ((u^(2*(n+1)))⁻¹)^n

theorem moment_step (n : ℕ) {Z Z' D S u E : ℚ}
    (hz : 0 < Z) (hz' : 0 ≤ Z') (hd : 0 ≤ D) (hu : 0 < u)
    (lo : u * Z ≤ S) (hi : S ≤ Z) (block : Z' * Z ≤ D * S^2)
    (split : S = u * Z + (1-u) + E) :
    Z'^(n+1) ≤ cost n D u + mult n D u * Z^(n+1) + signedTerm n D u Z E := by
  apply (signed_secant n hz hz' hd hu.le lo hi block split).trans
  have ha := pow_pos hu (2*(n+1))
  have h := mul_le_mul_of_nonneg_left (lower_moment n ha hz.le) (pow_nonneg hd (n+1))
  have hc : 0 ≤ D^(n+1) * u^(2*(n+1)) * Z^n := by positivity
  unfold cost mult
  linarith only [h, hc]

end CasselsMoments
