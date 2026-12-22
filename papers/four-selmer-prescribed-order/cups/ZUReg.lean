import ZUChar
import ZURead

/-! A continuous scalar correction with specified values on the
subgroup fixing the square root. No choice of generator of a local
Galois group is required. -/
noncomputable section
open TauCeti ContCohomology WeierstrassCurve CasselsRelations.Arith
namespace FourSelmer.Bridge
open Mixed Delta
variable {K : Type} [Field K] [CharZero K]
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K
set_option maxHeartbeats 760000
theorem coeff {s a b n : L} (A : CharBit K) (m : Controlled A s)
    (p : a^2-s^2*b^2 = n) (ne : n ≠ 0)
    (i : ∀ g : G, g a = a) (j : ∀ g : G, g b = b) (w : ∀ g : G, g n = n)
    (l : G → Bit) (r : ∀ g : G, Sees (K:=K) g (-n) (l g)) :
    ∃ c : G → Bit, Continuous c ∧
      (∀ g t, c t - c (g*t) + c g = (A.bit g + l g) * A.bit t) ∧
      ∀ g : G, A.bit g = 0 → Sees (K:=K) g (gamma s a b n) (c g) := by
  obtain ⟨h,h₂⟩ := IsAlgClosed.exists_pow_nat_eq (-n) (by decide : 0 < 2)
  obtain ⟨z,z₂⟩ := IsAlgClosed.exists_pow_nat_eq (gamma s a b n) (by decide : 0 < 2)
  have zh : h ≠ 0 := by rintro rfl;simp [ne] at h₂
  have zz : z ≠ 0 := by rintro rfl;exact gamma_ne p ne m.nz (by simpa using z₂.symm)
  have kk : 2*s/h ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) m.nz) zh
  let c (g : G) := correction (2*s/h) z (A.bit g) (g z)
  let f (g : G) : L →+* L := g.toAlgHom.toRingHom
  have mv (g : G) : f g (2*s/h) = eps (A.bit g + l g)*(2*s/h) :=
    norm_move (f g) (m.act g) ((r g).root h₂)
  have rt (g : G) : f g z = eps (c g)*branch (2*s/h) z (A.bit g) :=
    root_move (f g) h₂ p z₂ ne zz (m.act g) (i g) (j g) (w g)
  refine ⟨c,cont_correction _ _ zz A,?_,?_⟩
  · intro g t
    rw [sign_differential f A.bit (fun g => A.bit g + l g) c (2*s/h) z kk zz
      (fun _ _ _ => rfl) A.add mv rt g t]
    generalize c g = a₁
    generalize c t = a₂
    generalize (A.bit g + l g) * A.bit t = a₃
    revert a₁ a₂ a₃
    decide
  intro g hg
  refine ⟨z,z₂,?_⟩
  have d := rt g
  rw [hg] at d
  exact d

variable {X : WeierstrassCurve K} [X.IsElliptic]
theorem motion_read {T U : X.TorsionCoeff 2} (nu : U ≠ 0)
    {e i : L}
    (u : (X⁄(SeparableClosure K)).toAffine.Nonsingular i 0)
    (a : (X⁄(SeparableClosure K)).toAffine.polynomialY.evalEval i 0 = 0)
    (t : (X⁄(SeparableClosure K)).toAffine.Nonsingular e 0)
    (hu : U.val = X.pointCoeffEquiv (.some _ _ u))
    (ht : T.val = X.pointCoeffEquiv (.some _ _ t))
    (fi : ∀ g : G, g i = i)
    {H : X.TorsionCoeff 4} (h : (2:ℕ) • H = up X T)
    (v : ∀ g : G, g • T = T) (g : G) :
    Sees (K:=K) g (-(i-e)) (test nu (motion H h v g)) := by
  rw [neg_sub]
  refine read_half nu u a hu g (fi g) H.val t ?_ _ ?_
  · rw [←ht,←AddSubgroup.coe_add,←two_smul ℕ,h]
    rfl
  change (g • H).val = _ + (g • H - H).val
  rw [AddSubgroup.coe_sub,add_sub_cancel]

#print axioms coeff
#print axioms motion_read
end FourSelmer.Bridge
