module

public import CasselsArithmetic.DyadicHensel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
local notation "Z" => ℤ_[2]
local notation "R" => ℚ_[2]
variable {L : Type} [Field L] [CharZero L] [Algebra R L]
local notation "ι" => (algebraMap R L)

/- The slope computation works in any extension containing a root of T²-T-1. -/
omit [CharZero L] in
theorem slope_square {θ : L} (h : θ^2 = θ+1) (a b : ℤ) :
    IsSquare (1+8*(a:L)+8*(b:L)*θ) := by
  obtain ⟨t,e⟩ := slope a b
  let x : R := t
  have eq : (1+8*(a:R))*(x+2*x^2) = b*(1+16*x^2) := by
    have l := congrArg (fun z : Z => (z:R)) e
    simp only [PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_one,PadicInt.coe_pow,
      PadicInt.coe_intCast] at l
    exact l
  have sa : IsSquare (1+8*(a:R)) := by simpa only [PadicInt.coe_intCast] using dyadic_near (a:Z)
  have sb : IsSquare (1+16*x^2) := by
    convert dyadic_near (2*t^2) using 1
    change 1+16*x^2 = 1+8*(2*x^2)
    ring
  have nz : (1+16*x^2:R) ≠ 0 := by
    have sm : ‖(16:R)*x^2‖ < 1 := by
      rw [show (16:R) = 2^4 by norm_num,norm_mul,norm_pow,norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one t))).trans_lt
        (pow_lt_one₀ (norm_nonneg _) (by simpa using Padic.norm_p_lt_one (p := 2)) (by decide))
    intro e
    rw [show 16*x^2 = -1 by linear_combination e,norm_neg,norm_one] at sm
    exact lt_irrefl _ sm
  have u : IsSquare (ι ((1+8*(a:R))/(1+16*x^2))) := (sa.div sb).map ι
  convert u.mul (show IsSquare ((1+4*ι x*θ)^2) from ⟨_,sq _⟩) using 1
  have l := congrArg ι eq
  have n := (map_ne_zero_iff ι (algebraMap R L).injective).mpr nz
  simp only [map_mul,map_add,map_ofNat,map_one,map_pow,map_intCast,map_div₀] at l n ⊢
  field_simp
  linear_combination -8*θ*l - 16*(ι x)^2*(1+8*(a:L))*h

theorem slope_product {θ : L} (h : θ^2 = θ+1) {u m v n : ℤ}
    (a : u ≡ 1 [ZMOD 8]) (b : m ≡ 5 [ZMOD 8]) (c : v ≡ 1 [ZMOD 8]) (d : n ≡ 5 [ZMOD 8])
    :
    IsSquare (((u:L)-m*θ)*((v:L)-n*θ)) := by
  let A := 3*(u*(v-n)-m*n)
  let B := 3*(u*n-m*v)
  have j : A ≡ 1 [ZMOD 8] := by
    have t := (Int.ModEq.refl (3:ℤ) (n := 8)).mul ((a.mul (c.sub d)).sub (b.mul d))
    exact t.trans (by decide)
  have k : B ≡ 0 [ZMOD 8] := by
    have t := (Int.ModEq.refl (3:ℤ) (n := 8)).mul ((a.mul d).sub (b.mul c))
    exact t.trans (by decide)
  obtain ⟨i,hi⟩ := j.symm.dvd
  obtain ⟨l,hl⟩ := k.symm.dvd
  have left : IsSquare (3*((u:L)-m*θ)*((v:L)-n+n*θ)) := by
    convert slope_square h i l using 1
    have e : (A:L) = 1+8*(i:L) := by exact_mod_cast (show A = 1+8*i by omega)
    have f : (B:L) = 8*(l:L) := by exact_mod_cast (show B = 8*l by omega)
    rw [← e,← f]
    unfold A B
    push_cast
    linear_combination -3*(m:L)*n*h
  have right : IsSquare (3*((v:L)-n*θ)*((v:L)-n+n*θ)) := by
    have g : 3*(v*v-v*n-n*n) ≡ 1 [ZMOD 8] :=
      ((Int.ModEq.refl (3:ℤ) (n := 8)).mul (((c.mul c).sub (c.mul d)).sub (d.mul d))).trans (by decide)
    convert (square_eight g).map ι using 1
    rw [map_intCast];push_cast
    linear_combination -3*(n:L)^2*h
  by_cases z : (3:L)*((v:L)-n+n*θ) = 0
  · have g : 3*(v*v-v*n-n*n) ≡ 1 [ZMOD 8] :=
      ((Int.ModEq.refl (3:ℤ) (n := 8)).mul (((c.mul c).sub (c.mul d)).sub (d.mul d))).trans (by decide)
    have l : ((3*(v*v-v*n-n*n):ℤ):L) = 0 := by
      push_cast
      linear_combination ((v:L)-n*θ)*z+3*(n:L)^2*h
    have j : (3*(v*v-v*n-n*n):ℤ) = 0 := by exact_mod_cast l
    rw [j] at g
    exact (by decide : ¬(0:ℤ) ≡ 1 [ZMOD 8]) g |>.elim
  exact square_swap (x := 3*((v:L)-n+n*θ)) (by rw [mul_right_comm];exact left)
    (by rw [mul_right_comm];exact right) z
end
end CasselsRelations.Arith
