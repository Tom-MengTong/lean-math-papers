module

public import CasselsArithmetic.TraceBits

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

theorem minus_four (n : ℤ) : (n^2:ℤ) % 4 ≠ 3 := by
  have eq : n^2 % 4 = (n % 4)^2 % 4 := by rw [sq,sq,Int.mul_emod]
  rw [eq]
  have v := Int.emod_nonneg n (by decide : (4:ℤ) ≠ 0)
  have w := Int.emod_lt_of_pos n (by decide : (4:ℤ) > 0)
  interval_cases (n%4) <;> decide

theorem norm_mod {r : Row} {d : ℕ} (c : Certified r d) : r.N % 4 = 1 := by
  have odd : r.x % 2 = 1 := by
    have e : ¬(2:ℕ) ∣ r.x.natAbs :=
      (Nat.prime_two.coprime_iff_not_dvd.mp (c.unit10.symm.of_dvd_left (by decide)))
    have t : ¬(2:ℤ) ∣ r.x := fun h => e (Int.natAbs_dvd_natAbs.mpr h)
    rw [Int.dvd_iff_emod_eq_zero] at t
    omega
  let x := r.x / 2
  let y := r.y / 2
  have ex : r.x = 2*x+1 := by unfold x; omega
  have ey : r.y = 2*y := by have := c.evenY;unfold y;omega
  unfold Row.N Row.A Row.B
  rw [ex,ey]
  let v := 2*x^2 + 2*x - 5*(2*x+1)*y + 10*y^2
  have m : (2*x+1)*(2*x+1)-5*(2*x+1)*(2*y)+5*(2*y)*(2*y) = 2*v+1 := by
    unfold v;ring
  rw [m]
  have q : (2*v+1)*(2*v+1)-5*((2*x+1)*(2*y))*((2*x+1)*(2*y)) =
      (v^2+v-5*(2*x+1)^2*y^2)*4 + 1 := by ring
  rw [q,add_comm,Int.add_mul_emod_self_right]
  decide

theorem all_norms {d : ℕ} (c : ∀ i, Certified (b i) d) : (∏ i, (b i).N) % 4 = 1 := by
  suffices h : ∀ S : Finset J, (∏ i ∈ S, (b i).N) % 4 = 1 from h _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S e ih =>
    rw [Finset.prod_insert e,Int.mul_emod,norm_mod (c i),ih]
    decide

theorem square_mod {z : ℤ} (e : z % 4 = 1) (h : ∀ p, p.Prime → parity p z = 0) :
    ∃ a : ℤ, z = a^2 := by
  by_cases n : 0 < z
  · exact square_of_all n h
  have k : 0 < -z := by omega
  obtain ⟨a,t⟩ := square_of_all k (fun p pr => by simpa [parity] using h p pr)
  have := minus_four a
  omega

theorem exists_old (o : Old I) {p : ℕ} (pr : p.Prime) (hi : 5 < p) (d : p ∣ o.M) :
    ∃ i, o.p i = p := by
  have f : ¬p ∣ 40 := by
    have g : 40 = 2^3*5 := by decide
    rw [g,pr.dvd_mul]
    rintro (m|m)
    · have := Nat.le_of_dvd (by decide : 0 < 2) (pr.dvd_of_dvd_pow m)
      omega
    have := Nat.le_of_dvd (by decide : 0 < 5) m
    omega
  have v := (pr.dvd_mul.mp d).resolve_left f
  by_contra! h
  exact pr.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i m =>
    (Nat.coprime_primes pr (o.sys.prime i m)).mpr (h i).symm) v

theorem norm_zero (c : ∀ i, Certified (b i) o.d) (w : ∀ i, covered o (b i))
    {p : ℕ} (pr : p.Prime) (no : ∀ j, o.p j ≠ p) :
    parity p (∏ i, (b i).N) = 0 := by
  rw [sum p (fun i => Int.natAbs_ne_zero.mp (c i).n_ne)]
  apply Finset.sum_eq_zero
  intro i _
  apply zero_of_coprime pr (pr.coprime_iff_not_dvd.mpr _)
  intro d
  obtain ⟨j,t⟩ := exists_old o pr ((c i).atN p pr d).1 (w i p pr (Or.inr d))
  exact no j t

theorem norm_square (c : ∀ i, Certified (b i) o.d) (w : ∀ i, covered o (b i)) :
    (∃ a : ℤ, (∏ i, (b i).N) = a^2) ↔
    ∀ j, (∑ i, parity (o.p j) (b i).N) = 0 := by
  constructor
  · rintro ⟨a,e⟩ j
    rw [← sum (o.p j) (fun i => Int.natAbs_ne_zero.mp (c i).n_ne),e,square]
  intro e
  apply square_mod (all_norms c)
  intro p pr
  by_cases t : ∃ j, o.p j = p
  · obtain ⟨j,rfl⟩ := t
    rw [sum _ (fun i => Int.natAbs_ne_zero.mp (c i).n_ne),e]
  exact norm_zero c w pr (not_exists.mp t)

end Trace
end
end CasselsRelations.Arith
