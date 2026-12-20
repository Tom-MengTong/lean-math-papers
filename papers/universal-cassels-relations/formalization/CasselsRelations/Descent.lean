module

public import CasselsRelations.Variation

@[expose] public section
/-! Independence of the scalar lifts for every admissible batch,
even if no decomposition into quartets has been specified. -/
namespace CasselsRelations.Primes
open Finset

private theorem bits_product {p : ℕ} (pr : p.Prime) (S : Finset ℕ)
    (cop : ∀ l ∈ S, p.Coprime l) : nb p (∏ l ∈ S, l) = ∑ l ∈ S, nb p l := by
  induction S using Finset.induction_on with
  | empty => simp [nb_zero]
  | @insert l S h ih =>
    have c : ∀ j ∈ S, p.Coprime j := fun j hj => cop j (mem_insert_of_mem hj)
    rw [prod_insert h,sum_insert h,nb_mul pr (cop l (mem_insert_self _ _))
      (Nat.Coprime.prod_right c), ih c]

variable {I J : Type} [Fintype I] [Fintype J]
variable {o : Old I} {t : Request I J} (s : Seed o t) {S : Finset ℕ} {b : ℕ}

theorem Seed.zero_bit (h : Batch s.N b S) {p : ℕ} (pr : p.Prime) (hp : 2 < p)
    (pd : p ∣ s.N) : (∑ l ∈ S, nb l p) = 0 := by
  have cop (l) (hl : l ∈ S) := (((h.fresh l hl).cop s.positive).of_dvd_right pd).symm
  have flip (l) (hl : l ∈ S) : nb l p = nb p l := by
    have f := h.fresh l hl
    have ne := (Nat.coprime_primes pr f.1).mp (cop l hl)
    rw [reciprocity pr f.1 hp (by have := s.high.trans f.2.1; omega) ne,
      f.epsilon,mul_zero,zero_add]
  rw [sum_congr rfl flip, ← bits_product pr S cop,nb_congr (h.fixed.of_dvd pd)]
  simp [nb_zero]

theorem Seed.even_sum (h : Batch s.N b S) : (∑ _l ∈ S, (1 : F)) = 0 := by
  have eq (l) (hl : l ∈ S) := (h.fresh l hl).inert s.high
  rw [← sum_congr (s₁ := S) (s₂ := S) rfl eq]
  exact s.zero_bit h (by decide : Nat.Prime 5) (by decide) (dvd_trans (by decide : 5 ∣ 40) s.forty)

theorem Seed.zero_test (h : Batch s.N b S) (v : J → F) :
    (∑ l ∈ S, test s.q l v) = 0 := by
  unfold test
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← mul_sum,s.zero_bit h (s.prime j) (by have := s.gt j; omega) (s.q_dvd j),mul_zero]

theorem Seed.zero_reading (h : Batch s.N b S) (a c : F) (v : J → F) :
    (∑ l ∈ S, reading l (scalar s.q a c v)) = 0 := by
  have eq (l) (hl : l ∈ S) : reading l (scalar s.q a c v) = c * 1 + test s.q l v :=
    by rw [s.scalar_read (h.fresh l hl),mul_one]
  rw [sum_congr rfl eq,sum_add_distrib,← mul_sum,s.even_sum h,s.zero_test h,mul_zero,add_zero]

theorem Seed.descends (h : Batch s.N b S) (a c a' c' : F) (x y : J → F) :
    change S (scalar s.q a c x) (scalar s.q a' c' y) =
      ∑ l ∈ S, test s.q l x * test s.q l y := by
  have eq (l) (hl : l ∈ S) :
      reading l (scalar s.q a c x) * reading l (scalar s.q a' c' y) =
      c * reading l (scalar s.q a' c' y) + test s.q l x * c' + test s.q l x * test s.q l y := by
    rw [s.scalar_read (h.fresh l hl),s.scalar_read (h.fresh l hl)]
    ring
  rw [change,sum_congr rfl eq,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,
    s.zero_reading h,s.zero_test h,mul_zero,zero_mul,add_zero,zero_add]

theorem Seed.alternating (h : Batch s.N b S) (a c : F) (v : J → F) :
    change S (scalar s.q a c v) (scalar s.q a c v) = 0 := by
  rw [s.descends h, ← s.zero_test h v]
  apply sum_congr rfl
  intro l _
  rcases binary (test s.q l v) with e|e <;> simp [e]

/-- An alternating bilinear form on the split coordinates, valid for
all representatives obtained by changing sign and the factor of five. -/
theorem Seed.form (h : Batch s.N b S) :
    ∃ B : (J → F) →ₗ[F] (J → F) →ₗ[F] F, LinearMap.IsAlt B ∧
      ∀ a c a' c' x y, change S (scalar s.q a c x) (scalar s.q a' c' y) = B x y := by
  let f (l : ℕ) : (J → F) →ₗ[F] F :=
    { toFun := test s.q l
      map_add' := by
        intro x y
        simp [test,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro z x
        simp [test,mul_assoc,Finset.mul_sum] }
  let B := ∑ l ∈ S, (f l).smulRight (f l)
  have eq (a c a' c') (x y : J → F) :
      change S (scalar s.q a c x) (scalar s.q a' c' y) = B x y := by
    rw [s.descends h]
    simp only [B,LinearMap.sum_apply,LinearMap.smulRight_apply]
    rfl
  refine ⟨B,?_,eq⟩
  intro x
  rw [← eq 0 0 0 0,s.alternating h]

end CasselsRelations.Primes
