module

public import CasselsArithmetic.BalancePeel

@[expose] public section
namespace CasselsRelations.Arith.Balance
open Primes Classical
noncomputable section
open Primes

/-- A finite abelian group with a nondegenerate alternating pairing
in F₂ has order a power of four, without assuming a module structure. -/
theorem alternating_card {A : Type} [AddCommGroup A] [Finite A]
    (b : A →+ A →+ F) (a : ∀ x, b x x = 0) (p : regular b) :
    ∃ m : ℕ, Nat.card A = 2^(2*m) := by
  suffices aux : ∀ n, ∀ {B : Type} [AddCommGroup B] [Finite B], Nat.card B < n →
      ∀ c : B →+ B →+ F, (∀ x, c x x = 0) → regular c →
      ∃ m : ℕ, Nat.card B = 2^(2*m) from aux _ (Nat.lt_succ_self _) b a p
  intro n
  induction n with
  | zero => intro B _ _ h; omega
  | succ n ih =>
    intro B _ _ sz c ac pc
    by_cases s : Subsingleton B
    · exact ⟨0,Nat.card_eq_one_iff_unique.mpr ⟨s,⟨0⟩⟩⟩
    have : Nontrivial B := not_subsingleton_iff_nontrivial.mp s
    obtain ⟨x,nx⟩ := exists_ne (0:B)
    obtain ⟨y,nxy⟩ := not_forall.mp (mt (pc x) nx)
    obtain ⟨H,e,h⟩ := peel c ac pc x y ((binary _).resolve_left nxy)
    have t : 0 < Nat.card H := Nat.card_pos
    obtain ⟨m,v⟩ := ih (B := H) (by omega) (restrict c H) (fun x => ac x.val) h
    refine ⟨m+1,?_⟩
    rw [e,v,Nat.mul_add, mul_one,pow_add,Nat.mul_comm 4]
    rfl

theorem cancel (d q n m : ℕ) (e : d * q = 2^(2*n)) (f : q = 2^(2*m)) :
    ∃ k : ℕ, d = 2^(2*k) := by
  rw [f] at e
  have pos : 0 < d := Nat.pos_of_ne_zero (by
    intro z
    rw [z,zero_mul] at e
    exact (by positivity : 0 < (2:ℕ)^(2*n)).ne e)
  have h : 2^(2*m) ≤ (2:ℕ)^(2*n) := by
    rw [← e]
    exact Nat.le_mul_of_pos_left _ pos
  have u := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  refine ⟨n-m,Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2:ℕ)^(2*m)) ?_⟩
  rw [e,← pow_add,show 2*(n-m)+2*m = 2*n by omega]

end
end CasselsRelations.Arith.Balance
