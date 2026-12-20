module

public import CasselsArithmetic.OldParity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

theorem two_parity {d : ℕ} (g : Good r D) (c : Certified r d) (e : D ≡ 13 [MOD 40])
    (z : ℚ_[2]) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
    (hit (coeffA r D) (coeffB r D) z → EvenVal z) ∧
    (hit (-2*coeffA r D) (coeffT r D) z → EvenVal z) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
  have cp (m : ℕ) (t : 2 ∣ m → 5 < 2) : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun a => (by decide : ¬5 < 2) (t a))
  have nd : ‖(D:ℚ_[2])‖ = 1 := by
    apply nat_norm
    exact cp D (by unfold Nat.ModEq at e;omega)
  have nw := int_norm (z := r.W) (cp _ (fun t => (c.atW 2 Nat.prime_two t).1))
  have nn := nat_norm (cp _ (fun t => (c.atN 2 Nat.prime_two t).1))
  have nf := five_norm (p := 2) (by decide)
  have a : ‖(coeffA r D : ℚ_[2])‖ ≤ 1 := by
    unfold coeffA;push_cast
    rw [norm_mul,nd,mul_one]; exact Padic.norm_int_le_one _
  constructor
  · intro h
    apply unit_even h a
    unfold coeffB
    push_cast
    rw [norm_mul,norm_mul,norm_pow,norm_pow,nw,nd,nf]
    norm_num
  · intro h
    apply even_scale (a := -2*coeffA r D) (p := 2) (k := 4) h (by norm_num)
    · unfold coeffA
      rw [twice_half]
      push_cast
      rw [show (-2:ℚ_[2])*(2*halfA r*D) = -(4*(halfA r:ℚ_[2])*D) by ring,
        norm_neg,norm_mul,norm_mul,nd,mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
    · unfold coeffT
      simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,
        norm_mul,norm_pow,nf,nd,nn,one_mul,one_pow,mul_one]
    · exact sq_even ⟨2,by norm_num⟩

end
end CasselsRelations.Arith
