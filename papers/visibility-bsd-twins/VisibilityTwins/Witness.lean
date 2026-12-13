module

public import VisibilityTwins.Doubling

@[expose] public section

/-! The explicit point (12) has infinite order for every permitted input. -/
namespace VisibilityTwins.Input
open WeierstrassCurve Affine
open Affine.Point (some)
variable (i : Input)

def px := (i.U:ℚ)^2*i.q/4
def py := (i.U:ℚ)^2*(i.q:ℚ)^2/8

lemma U_ne : (i.U:ℚ) ≠ 0 := by exact_mod_cast Int.natAbs_pos.mp i.primeU.pos
lemma V_ne : (i.V:ℚ) ≠ 0 := by exact_mod_cast Int.natAbs_pos.mp i.primeV.pos
lemma q_ne : (i.q:ℚ) ≠ 0 := by exact_mod_cast i.primeQ.ne_zero
lemma D_ne : (i.D:ℚ) ≠ 0 := by exact_mod_cast i.D_pos.ne'
lemma px_ne : i.px ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ i.U_ne) i.q_ne) (by norm_num)

theorem coordinates : i.px = (i.D:ℚ)*(i.U/(4*(i.V:ℚ))) ∧
    i.py = (i.D:ℚ)^2*(1/(8*(i.V:ℚ)^2)) := by
  have hv := i.V_ne
  simp only [D,px,py,Int.cast_mul,Int.cast_natCast]
  constructor <;> field_simp

theorem witness_nonsingular : (Aux (i.D:ℚ)).Nonsingular i.px i.py := by
  have he : (i.q:ℚ) = (i.U:ℚ)^2 + 4*(-199290)*i.U*i.V + 16*9930136905*(i.V:ℚ)^2 := by
    exact_mod_cast i.eqn
  rw [← equation_iff_nonsingular_of_Δ_ne_zero (aux_smooth i.D_ne), Aux, equation]
  simp only [px,py,D,Int.cast_mul,Int.cast_natCast]
  linear_combination (i.U:ℚ)^4*(i.q:ℚ)^3/64 * he

def witnessPoint : (Aux (i.D:ℚ)).Point := some i.px i.py i.witness_nonsingular

lemma prime_nonsquare : ¬IsSquare (i.q:ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨m,hm⟩
  have he : i.q ∣ m := i.primeQ.dvd_of_dvd_pow (n:=2) (by rw [sq,← hm])
  exact Nat.squarefree_iff_prime_squarefree.mp i.primeQ.prime.squarefree i.q i.primeQ
    (by rw [hm] at *; exact mul_dvd_mul he he)

lemma B_nonsquare {n : ℕ} (hn : n % 5 = 1) : ¬ IsSquare (9930136905*(n:ℚ)) := by
  rw [← Nat.cast_ofNat (R:=ℚ) (n:=9930136905), ← Nat.cast_mul, Rat.isSquare_natCast_iff]
  rintro ⟨m,hm⟩
  have he : (9930136905*n:ℕ) % 25 = 5 := by omega
  rw [hm, Nat.mul_mod] at he
  have h : ∀ j : Fin 25, j.val*j.val % 25 ≠ 5 := by decide
  exact h ⟨m%25,Nat.mod_lt m (by decide)⟩ he

theorem witness_infinite : ¬ IsOfFinAddOrder i.witnessPoint := by
  apply Kummer.point_infinite i.witness_nonsingular i.px_ne
  · intro h
    have he := h.div (IsSquare.sq (i.D:ℚ))
    have hd := i.D_ne
    apply B_nonsquare (n:=1) (by decide)
    simpa [hd] using he
  · intro h
    apply i.prime_nonsquare
    have hu := i.U_ne
    convert h.div (IsSquare.sq ((i.U:ℚ)/2)) using 1
    unfold px
    field_simp
    ring
  · intro h
    apply B_nonsquare i.q_residues.2.1
    have hd := i.D_ne
    have hu := i.U_ne
    have hq := i.q_ne
    convert h.mul (IsSquare.sq ((i.U:ℚ)*i.q/(2*(i.D:ℚ)))) using 1
    unfold px
    field_simp
    ring
  · intro t
    have hd := sq_pos_of_ne_zero i.D_ne
    nlinarith only [hd,sq_nonneg (t - 99645*(i.D:ℚ))]

end VisibilityTwins.Input
