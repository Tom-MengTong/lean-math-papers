module

public import CasselsArithmetic.SurveySetup

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Survey
open Primes CasselsRelations.Frame Delta
variable {I J P : Type} [Fintype I] [Fintype P]
  {r : Row} {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
  (u : Setup r b D o q l) {p : ℕ} [hp : Fact p.Prime]
include u
theorem Setup.class40 : D ≡ 13 [MOD 40] :=
  (u.adm.2.2.of_dvd o.dvd).trans o.class40

theorem Setup.fresh (d : p ∣ D) : ∀ i, p.Coprime (o.p i) := by
  intro i
  apply hp.out.coprime_iff_not_dvd.mpr
  intro e
  have dv := dvd_trans e (o.old_dvd i)
  have a : (D:ZMod p) = o.d :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (u.adm.2.2.of_dvd dv)
  exact nz hp.out (o.unit.symm.of_dvd_left dv) (a.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr d))

theorem Setup.out (i : P) : ¬ o.p i ∣ D := by
  intro e
  let _ : Fact (o.p i).Prime := ⟨Trace.pr o i⟩
  exact (Trace.pr o i).coprime_iff_not_dvd.mp (u.fresh e i) dvd_rfl

theorem Setup.coprime (i : P) (j : J) : o.p i ≠ q j := fun e => u.out i (e.symm ▸ u.sp.dv j)

theorem Setup.sq (j : J) [Fact (q j).Prime] : IsSquare (5:ℚ_[q j]) :=
  EveryPlace.at_split (by have := u.sp.large j;omega) (u.sp.large j).ne'
    (by simpa using nb_zero.mp (((u.all _ (u.sp.pr j)).mpr ⟨j,rfl⟩).2))

theorem Setup.no_five (j : J) : ¬ q j ∣ 5 :=
  fun d => (u.sp.large j).not_ge (Nat.le_of_dvd (by decide) d)

omit hp in
theorem Setup.avoid (out : ¬ p ∣ D) (i : J) : p ≠ q i :=
  fun e => out (e.symm ▸ u.sp.dv i)

omit u in
theorem no_root (no : ¬IsSquare (5:ZMod p)) :
    ¬∃ z : ℤ_[p], z^2 = 5 := by
  rintro ⟨z,m⟩
  apply no
  exact ⟨PadicInt.toZMod z, by rw [← sq,← map_pow,m,map_ofNat]⟩

theorem Setup.inert_vanish (no : ¬ IsSquare (5:ZMod p)) :
    (∑ i, Trace.M p (b i)) = 0 ∧ (∑ i, Trace.orient p (b i)) = 0 ∧
    (∑ i, Trace.W p (b i)) = 0 := by
  have nr := no_root no
  have k (i : I) : ¬ (p ∣ (b i).W.natAbs ∨ p ∣ (b i).N.natAbs) :=
    fun e => nr (Trace.split_place (u.cert i) e)
  refine ⟨Finset.sum_eq_zero (fun i _ => Trace.zero_of_coprime hp.out
    (hp.out.coprime_iff_not_dvd.mpr (fun a => k i (.inr a)))),?_,
    Finset.sum_eq_zero (fun i _ => Trace.zero_of_coprime hp.out
    (hp.out.coprime_iff_not_dvd.mpr (fun a => k i (.inl a))))⟩
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold Trace.orient
  rw [dite_eq_left hp.out]
  exact dite_eq_right nr

end Survey
end
end CasselsRelations.Arith
