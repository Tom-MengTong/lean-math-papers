module

public import CasselsArithmetic.TraceProduct

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

theorem square_mod_four (a : ℤ) : a^2 % 4 = a % 2 := by
  have i := Int.emod_nonneg a (by decide : (2:ℤ) ≠ 0)
  have h := Int.emod_lt_of_pos a (by decide : (2:ℤ) > 0)
  have e : a^2 = a % 2 + (a % 2 * (a/2) + (a/2)^2)*4 := by
    have f : a % 2 * (a % 2) = a % 2 := by interval_cases (a % 2) <;> decide
    have t : a = a % 2 + 2*(a/2) := by omega
    linear_combination (a + a%2 + 2*(a/2))*t + f
  rw [e,Int.add_mul_emod_self_right]
  omega

structure Data (b : J → Row) where
  A : ℤ
  B : ℤ
  a : ℤ
  C : ℤ
  coords : Coords b A B
  norm : (∏ i, (b i).N) = a^2
  ap : 0 < a
  cp : 0 < C
  trace_eq : 2*C = A+a

theorem make {d : ℕ} (c : ∀ i, Certified (b i) d) {z : ℤ} (j : (∏ i, (b i).N) = z^2) :
    Nonempty (Data b) := by
  obtain ⟨A,B,f⟩ := coordinates b
  have m := all_norms c
  have a₀ : z^2 % 4 = 1 := j ▸ m
  rw [square_mod_four] at a₀
  have k : A^2 - 5*B^2 = z^2 := f.norm.symm.trans j
  have n : z ≠ 0 := by omega
  have t := f.pos c j n
  have v := square_mod_four A
  have w := square_mod_four B
  rw [j,← k] at m
  have ap := abs_pos.mpr n
  have y : |z| % 2 = 1 := by rw [← square_mod_four,sq_abs,square_mod_four];exact a₀
  refine ⟨⟨A,B,|z|,(A+|z|)/2,f,by rw [j,sq_abs],abs_pos.mpr n,?_,?_⟩⟩ <;> omega

variable (s : Data b)

theorem Data.polar : s.A^2-5*s.B^2 = s.a^2 := (Coords.norm s.coords).symm.trans s.norm

theorem Data.square : s.C * (s.A-s.C) * 4 = 5*s.B^2 := by
  linear_combination s.polar + (s.A-s.a-2*s.C)*s.trace_eq

theorem Data.field {K : Type} [Field K] [CharZero K] {u : K} (hu : u^2 = 5) :
    ((∏ i, rowVal (b i) u) + s.a)^2 = 4*s.C * ∏ i, rowVal (b i) u := by
  have e : (s.A:K)^2 - 5*(s.B:K)^2 = (s.a:K)^2 := by exact_mod_cast s.polar
  have t : 2*(s.C:K) = s.A + (s.a:K) := by exact_mod_cast s.trace_eq
  rw [s.coords _ hu]
  linear_combination -e - 2*(s.A+u*s.B)*t + (s.B:K)^2*hu

theorem Data.support {p : ℕ} (pr : p.Prime) (np : p ≠ 5)
    (m : ¬ p ∣ (∏ i, (b i).N).natAbs) : parity p s.C = 0 := by
  by_cases q : p ∣ s.C.natAbs
  · have w : ¬p ∣ (s.A-s.C).natAbs := by
      intro l
      have q' : (p:ℤ) ∣ s.C := by exact_mod_cast (Int.natAbs_dvd_natAbs.mp (by simpa using q) : (p:ℤ) ∣ s.C)
      have l' : (p:ℤ) ∣ s.A-s.C := Int.natAbs_dvd_natAbs.mp (by simpa using l)
      have r : (p:ℤ) ∣ s.a := by
        rw [show s.a = s.C - (s.A-s.C) by linarith [s.trace_eq]]
        exact dvd_sub q' l'
      apply m
      rw [s.norm]
      simpa using Int.natAbs_dvd_natAbs.mpr (dvd_pow r (by decide : (2:ℕ) ≠ 0))
    have l := (pr.coprime_iff_not_dvd.mpr w)
    have nz : s.A - s.C ≠ 0 := by intro t;apply w;simp [t]
    have nz' := mul_ne_zero s.cp.ne' nz
    have y : s.B ≠ 0 := by
      intro v
      exact (mul_ne_zero nz' (by decide : (4:ℤ) ≠ 0)) (by rw [s.square,v];simp)
    have e := congrArg (parity p) s.square
    have f : parity p 5 = 0 := by simpa [np] using prime_bit pr (by decide : Nat.Prime 5)
    have a : parity p 4 = 0 := by simpa using (Trace.square p 2)
    rw [mult p nz' (by decide),mult p s.cp.ne' nz,zero_of_coprime pr l,a,
      mult p (by decide) (pow_ne_zero _ y),f,Trace.square,add_zero,add_zero,add_zero] at e
    exact e
  exact zero_of_coprime pr (pr.coprime_iff_not_dvd.mpr q)

end Trace
end
end CasselsRelations.Arith
