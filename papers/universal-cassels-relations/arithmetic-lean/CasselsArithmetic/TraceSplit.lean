module

public import CasselsArithmetic.TracePlace

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

variable {p d : ℕ} [ppr : Fact p.Prime] {r : Row}

theorem of_dvd {z : ℤ} (e : p ∣ z.natAbs) : (z:ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd_natAbs.mp (by simpa using e))

theorem at_N (c : Certified r d) (l : p ∣ r.N.natAbs) :
    (r.B:ZMod p) ≠ 0 ∧ (r.A:ZMod p)^2 = 5 * (r.B:ZMod p)^2 := by
  have e := of_dvd l
  simp only [Row.N,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_eq_zero] at e
  refine ⟨?_,by simpa [sq,mul_assoc] using e⟩
  intro k
  have v : (r.A:ZMod p) = 0 := by simpa [k] using e
  exact (c.atN p ppr.out l).2 (by simp [Row.a,k,v])

theorem at_W (c : Certified r d) (l : p ∣ r.W.natAbs) :
    (r.y:ZMod p) ≠ 0 ∧ (r.x:ZMod p)^2 = 5 * (r.y:ZMod p)^2 := by
  have e := of_dvd l
  simp only [Row.W,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_eq_zero] at e
  refine ⟨?_,by simpa [sq,mul_assoc] using e⟩
  intro k
  have v : (r.x:ZMod p) = 0 := by simpa [k] using e
  exact (c.atW p ppr.out l).2 (by simp [Row.a,Row.A,Row.B,k,v])

theorem split_place (c : Certified r d) (l : p ∣ r.W.natAbs ∨ p ∣ r.N.natAbs) :
    ∃ u : ℤ_[p], u^2 = 5 := by
  have h : 5 < p := l.elim (fun t => (c.atW p ppr.out t).1) (fun t => (c.atN p ppr.out t).1)
  have b {x y : ZMod p} (e : y ≠ 0 ∧ x^2 = 5*y^2) : ∃ u : ℤ_[p], u^2 = 5 := by
    have cp := (Nat.coprime_primes ppr.out (by decide : Nat.Prime 5)).mpr h.ne'
    have f : (PadicInt.toZMod (5:ℤ_[p])) = (x/y)*(x/y) := by
      rw [← sq,div_pow,e.2,mul_div_cancel_right₀ _ (pow_ne_zero _ e.1),map_ofNat]
    obtain ⟨u,hu,_⟩ := lift_square (by omega) (by simpa [map_ofNat] using nz ppr.out cp) f
    exact ⟨u,hu⟩
  exact l.elim (fun t => b (at_W c t)) (fun t => b (at_N c t))

theorem coe_sq {u : ℤ_[p]} (e : u^2 = 5) : (u:ℚ_[p])^2 = 5 := by
  rw [← PadicInt.coe_pow,e]
  simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := p) 5

/-- Canonical choice used only to name one side. -/
def orient (p : ℕ) (r : Row) : F :=
  if pr : p.Prime then
    letI : Fact p.Prime := ⟨pr⟩
    if e : ∃ u : ℤ_[p], u^2 = 5 then side (e.choose:ℚ_[p]) r else 0
  else 0

theorem orient_eq (e : ∃ u : ℤ_[p], u^2 = 5) (r : Row) :
    orient p r = side (e.choose:ℚ_[p]) r := by
  unfold orient
  rw [dite_eq_left ppr.out]
  exact dite_eq_left e

theorem Data.orient (s : Data b) (c : ∀ i, Certified (b i) d) (np : p ≠ 5) :
    parity p s.C = ∑ i, Trace.orient p (b i) := by
  by_cases e : ∃ u : ℤ_[p], u^2 = 5
  · simp only [orient_eq e]
    exact s.read_local (fun i => Int.natAbs_ne_zero.mp (c i).n_ne) (coe_sq e.choose_spec)
  have m : ¬ p ∣ (∏ i, (b i).N).natAbs := by
    rw [Int.natAbs_prod]
    exact ppr.out.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
      ppr.out.coprime_iff_not_dvd.mpr (fun t => e (split_place (c i) (Or.inr t))))
  rw [s.support ppr.out np m]
  symm
  apply Finset.sum_eq_zero
  intro i _
  unfold Trace.orient
  rw [dite_eq_left ppr.out]
  exact dite_eq_right e

end Trace
end
end CasselsRelations.Arith
