module

public import CasselsArithmetic.TwoParity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

theorem avoid_admissible (s : Admissible o D) (e : covered o r) (dv : p ∣ D) : Away r p := by
  have pr := (Fact.out : p.Prime)
  have ne : ¬p ∣ o.M := by
    intro d
    have a : (D:ZMod p) = o.d :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (s.2.2.of_dvd d)
    exact nz pr (o.unit.symm.of_dvd_left d) (a.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr dv))
  exact ⟨pr.coprime_iff_not_dvd.mpr (fun h => ne (e p pr (Or.inl h))),
    pr.coprime_iff_not_dvd.mpr (fun h => ne (e p pr (Or.inr h)))⟩

theorem inert_both_admissible (g : Good r D) (s : Admissible o D) (e : covered o r)
    (odd : 2 < p) (np : p ≠ 5) (dv : p ∣ D) (q : ¬IsSquare (5:ZMod p)) (z : R) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
    (hit (coeffA r D) (coeffB r D) z → EvenVal z) ∧
    (hit (-2*coeffA r D) (coeffT r D) z → EvenVal z) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
  have pr := (Fact.out : p.Prime)
  have aw := avoid_admissible s e dv
  have ns : ¬ IsSquare (5:R) := by
    simpa using (nonsquare_int (p := p) (a := 5) odd (by simpa using q)).2
  have n2 : ‖(2:R)‖ = 1 := by
    simpa using nat_norm ((Nat.coprime_primes pr Nat.prime_two).mpr odd.ne')
  have n4 : ‖(4:R)‖ = 1 := by rw [show (4:R) = 2^2 by norm_num,norm_pow,n2,one_pow]
  have n16 : ‖(16:R)‖ = 1 := by rw [show (16:R) = 4^2 by norm_num,norm_pow,n4,one_pow]
  have nd := norm_twist s.2.1 dv
  have le : ‖(coeffA r D:R)‖ ≤ δ := by
    unfold coeffA;push_cast
    rw [norm_mul,nd]
    exact mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)
  have b : ‖(coeffB r D:R)‖ = δ^2 := by
    simp only [coeffB,Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast,Rat.cast_natCast,
      Rat.cast_ofNat,norm_mul,norm_pow,five_norm np,int_norm aw.1,nd,one_pow,one_mul]
  have t : ‖(coeffT r D:R)‖ = δ^2 := by
    simp only [coeffT,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
      Rat.cast_ofNat,norm_mul,norm_pow,five_norm np,nat_norm aw.2,n4,nd,one_pow,one_mul]
  have eq : (coeffA r D:R)^2 - 4*coeffB r D = coeffT r D := by
    exact_mod_cast norm_relation r D
  have eq' : (((-2*coeffA r D:ℚ):R))^2 - 4*coeffT r D = 16*coeffB r D := by
    rw [← eq];push_cast;ring
  have excl (k x : R) (q : x = 5*k^2) (n : ‖x‖ = δ^2) : ¬IsSquare x := by
    have nz : k ≠ 0 := by
      intro h
      have pos : 0 < δ := uniformizer_pos
      rw [q,h] at n
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,norm_zero] at n
      exact (pow_pos pos 2).ne n
    rw [q,mul_comm,cancel_square _ nz]
    exact ns
  constructor
  · intro h
    apply inert_even odd h le b
    · rw [eq,t]
    rw [eq]
    apply excl (4*(r.N.natAbs:R)*D) _ _ t
    unfold coeffT;push_cast;ring
  · intro h
    apply inert_even odd h _ t
    · rw [eq',norm_mul,n16,one_mul,b]
    · rw [eq']
      refine excl (4*(r.W:R)^2*D) _ ?_ ?_
      · unfold coeffB;push_cast;ring
      · rw [norm_mul,n16,one_mul,b]
    push_cast
    rw [norm_mul,norm_neg,n2,one_mul];exact le

theorem avoid_old (s : Aligned o L f D) (e : covered o r) (dv : p ∣ D) : Away r p :=
  avoid_admissible s.admissible e dv

theorem inert_both (g : Good r D) (s : Aligned o L f D) (e : covered o r)
    (odd : 2 < p) (np : p ≠ 5) (dv : p ∣ D) (out : ∀ i, p ≠ f i) (z : R) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
    (hit (coeffA r D) (coeffB r D) z → EvenVal z) ∧
    (hit (-2*coeffA r D) (coeffT r D) z → EvenVal z) :=
  inert_both_admissible g s.admissible e odd np dv (by
    intro b
    obtain ⟨i,hi⟩ := (s.split _ Fact.out).mp ⟨dv,nb_zero.mpr (by simpa using b)⟩
    exact out i hi.symm) z

end
end CasselsRelations.Arith
