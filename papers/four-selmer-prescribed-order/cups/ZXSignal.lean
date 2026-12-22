import ZWTerm
import ZURes

/-! A scalar-labelled cocycle and its compatible characters over all
completions. Positivity of the natural label forces real vanishing. -/
noncomputable section
open WeierstrassCurve TauCeti ContCohomology CasselsRelations.Arith
open Delta
namespace FourSelmer.Bridge
variable {K : Type} [Field K] [CharZero K]
    {X : WeierstrassCurve K} {T : X.TorsionCoeff 2}
    {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
    {a : ℕ} {A : CharBit K} {s : SeparableClosure K}
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K

def OnAxis (x : Z1 G (X.TorsionCoeff 2)) (T : X.TorsionCoeff 2) (a : ℕ) : Prop :=
  ∀ g : G, ∃ b, Sees (K:=K) g a b ∧ x.val g = select T b

structure Signal (x : Z1 G (X.TorsionCoeff 2)) (T : X.TorsionCoeff 2)
    (a : ℕ) (A : CharBit K) (s : L) : Prop where
  control : Controlled A s
  sq : s^2 = a
  law : ∀ g : G, x.val g = select T (A.bit g)

theorem OnAxis.take (h : OnAxis x T a) (d : a ≠ 0) : ∃ A s, Signal x T a A s := by
  obtain ⟨s,u⟩ := IsAlgClosed.exists_pow_nat_eq (a:L) (by decide : 0 < 2)
  have w : (a:L) ≠ 0 := Nat.cast_ne_zero.mpr d
  have n : s ≠ 0 := fun j => w (by rw [←u,j];simp)
  have e : ∀ g : G, g (s^2) = s^2 := by intro g;rw [u,map_natCast]
  have m : Controlled (character s n e) s := ⟨n,phase_move e⟩
  refine ⟨_,_,m,u,fun g => ?_⟩
  obtain ⟨b,v,t⟩ := h g
  rw [t,v.unique ⟨s,u,m.act g⟩ w]

theorem Signal.carries (h : Signal x T a A s) (d : a ≠ 0) :
    Carries A (Units.mk0 (a:K) (Nat.cast_ne_zero.mpr d)) := by
  apply carries_of_root h.control
  rw [h.sq,Units.val_mk0,map_natCast]

theorem Signal.zero (h : Signal x T a A s) (r : ∃ y : K, y^2 = a) : x = 0 := by
  obtain ⟨y,u⟩ := r
  have e : (algebraMap K L y)^2 = s^2 := by rw [←map_pow,u,map_natCast,h.sq]
  have k (g : G) : g s = s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e.symm with j|j
    · rw [j,g.commutes]
    rw [j,map_neg,g.commutes]
  apply Subtype.ext
  ext g : 1
  change x.val g = 0
  rw [h.law,(h.control.fixed g).mp (k g),select,ite_eq_left rfl]

section
variable {W : WeierstrassCurve ℚ} {U : W.TorsionCoeff 2}
    {z : Z1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff 2)}
    {B : CharBit ℚ} {t : SeparableClosure ℚ}

theorem Signal.loc (ι : SeparableClosure ℚ →ₐ[ℚ] L) (h : Signal z U a B t) :
    Signal (localRep ι z) (W.torsionCoeffBaseChange ι 2 U) a (restrict ι B) (ι t) :=
  ⟨h.control.res ι,by rw [←map_pow,h.sq,map_natCast],res_source ι h.law⟩

theorem Signal.real (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ)
    (h : Signal z U a B t) : localRep ι z = 0 :=
  (h.loc ι).zero ⟨Real.sqrt a,Real.sq_sqrt (Nat.cast_nonneg _)⟩
end

#print axioms OnAxis.take
#print axioms Signal.real
end FourSelmer.Bridge
