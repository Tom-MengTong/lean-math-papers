module

public import CasselsArithmetic.Exclude

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖

theorem five_norm (np : p ≠ 5) : ‖(5:R)‖ = 1 := by
  simpa using nat_norm ((Nat.coprime_primes (Fact.out : p.Prime) (by decide : Nat.Prime 5)).mpr np)

theorem nonsquare_int (odd : 2 < p) {a : ℤ} (n : ¬IsSquare (a:ZMod p)) :
    ‖(a:R)‖ = 1 ∧ ¬IsSquare (a:R) := by
  have z : PadicInt.toZMod (a : ℤ_[p]) ≠ 0 := by rw [map_intCast];exact nonsq_ne n
  have h := unit_square odd z
  rw [map_intCast,PadicInt.coe_intCast] at h
  exact ⟨le_antisymm (Padic.norm_int_le_one _) (not_lt.mp (by
    rw [← PadicInt.coe_intCast,← PadicInt.norm_def,small_iff];exact z)),mt h.mp n⟩

theorem unit_even {a b : ℚ} [(model a b).IsElliptic] {z : R}
    (h : hit a b z) (ha : ‖(a:R)‖ ≤ 1) (hb : ‖(b:R)‖ = 1) : EvenVal (p := p) z := by
  exact even_scale (a := a) (p := p) (k := 1) h (by simp) (by rw [norm_one];exact ha) (by rw [norm_one,one_pow];exact hb)
    ⟨1,by simp⟩

theorem outside_odd {a b : ℚ} [(model a b).IsElliptic] {z : R}
    (h : hit a b z) (odd : 2 < p) (np : p ≠ 5) {u k : ℤ} (ha : a = u)
    (hb : b = 5*(k:ℚ)^2) (nz : k ≠ 0)
    (node : (k:ZMod p) = 0 → ¬IsSquare (u:ZMod p)) : EvenVal (p := p) z := by
  have da : (a:R) = u := by rw [ha];push_cast;rfl
  have db : ‖(b:R)‖ = ‖(k:R)‖^2 := by rw [hb];push_cast;rw [norm_mul,five_norm np,one_mul,norm_pow]
  by_cases d : (k:ZMod p) = 0
  · have q := nonsquare_int odd (node d)
    have e : (k:R) ≠ 0 := by exact_mod_cast nz
    refine node_even (a := a) (b := b) odd h (by rw [da,q.1]) (by rw [da];exact q.2)
      ?_ ⟨k,db⟩ (norm_pos_iff.mp (by rw [db];positivity))
    rw [db]
    exact pow_le_one₀ (norm_nonneg _) (Padic.norm_int_le_one _)
  have t : ‖(k:R)‖ = 1 := by
    apply le_antisymm (Padic.norm_int_le_one _)
    apply not_lt.mp
    rw [← PadicInt.coe_intCast,← PadicInt.norm_def,small_iff,map_intCast]
    exact d
  exact unit_even h (by rw [da];exact Padic.norm_int_le_one _) (by rw [db,t,one_pow])

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

theorem outside_admissible (g : Good r D) (c : Certified r o.d) (s : Admissible o D)
    (e : covered o r) (odd : 2 < p) (np : p ≠ 5) (out : ¬ p ∣ D) (z : R) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
    (hit (coeffA r D) (coeffB r D) z → EvenVal z) ∧
    (hit (-2*coeffA r D) (coeffT r D) z → EvenVal z) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
  have pr := (Fact.out : p.Prime)
  have nd : (D:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp out
  have cls (a : p ∣ r.W.natAbs ∨ p ∣ r.N.natAbs) : (D:ZMod p) = o.d :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (s.2.2.of_dvd (e p pr a))
  have wn : r.W ≠ 0 := Int.natAbs_ne_zero.mp g.w
  have nn := g.n
  have pd := g.d
  constructor
  · intro h
    refine outside_odd h odd np (u := r.a * D) (k := r.W^2 * D)
      (by simp [coeffA]) (by simp [coeffB];ring) (by positivity) ?_
    intro q
    push_cast at q
    have w0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp q).resolve_right nd)
    have dv : p ∣ r.W.natAbs := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rcases le_total 0 r.W with t|t
      · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg t,w0]
      · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos t,Int.cast_neg,w0,neg_zero])
    simpa only [Int.cast_mul,Int.cast_natCast,cls (Or.inl dv)] using (c.atW p pr dv).2
  · intro h
    refine outside_odd h odd np (u := -2*r.a * D) (k := 4*(r.N.natAbs:ℤ) * D)
      (by simp [coeffA,mul_assoc]) (by simp [coeffT];ring) (by positivity) ?_
    intro q
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at q
    have two : (2:ZMod p) ≠ 0 := by
      simpa using nz pr (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) odd))
    have four : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p) = 2^2 by norm_num];exact pow_ne_zero _ two
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_right nd)).resolve_left four)
    simpa only [Int.cast_mul,Int.cast_natCast,cls (Or.inr dv)] using (c.atN p pr dv).2

theorem outside_both (g : Good r D) (c : Certified r o.d) (s : Aligned o L f D)
    (e : covered o r) (odd : 2 < p) (np : p ≠ 5) (out : ¬ p ∣ D) (z : R) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
    (hit (coeffA r D) (coeffB r D) z → EvenVal z) ∧
    (hit (-2*coeffA r D) (coeffT r D) z → EvenVal z) :=
  outside_admissible g c s.admissible e odd np out z

end
end CasselsRelations.Arith
