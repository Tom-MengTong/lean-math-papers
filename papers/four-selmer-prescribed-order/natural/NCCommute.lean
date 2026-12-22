import NCExact

/-! The commuting condition is now stated in degree one, before
any evaluation on a generator. -/
open TauCeti TauCeti.ContCohomology WeierstrassCurve
open FourSelmer.Twist FourSelmer.Favored
noncomputable section
namespace FourSelmer.Boundary
variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (h : Good W)

def coefficient (J : Subgroup (AbsoluteGaloisGroup ℚ))
    (f : W.TorsionCoeff 2 →+ W.TorsionCoeff 2) :
    W.TorsionCoeff 2 →+[J] W.TorsionCoeff 2 where
  toFun := f
  map_zero' := f.map_zero
  map_add' := f.map_add
  map_smul' σ x := by
    change f (σ.val • x) = σ.val • f x
    rw [trivial W h,trivial W h]

def push (J : Subgroup (AbsoluteGaloisGroup ℚ))
    (f : W.TorsionCoeff 2 →+ W.TorsionCoeff 2) :=
  explicitCoeff1 J _ (coefficient W h J f) continuous_of_discreteTopology

def Commutes (f : W.TorsionCoeff 2 →+ W.TorsionCoeff 2) : Prop :=
  ∀ σ x, push W h (closed σ) f (connecting W h (closed σ) x) =
    connecting W h (closed σ) (f x)

lemma read (f : W.TorsionCoeff 2 →+ W.TorsionCoeff 2) (e : Commutes W h f)
    (σ : AbsoluteGaloisGroup ℚ) (x : W.TorsionCoeff 2) :
    f (D W h σ x) = D W h σ (f x) := by
  obtain ⟨z,p,u⟩ := represents W h (closed σ) x
  obtain ⟨y,q,v⟩ := represents W h (closed σ) (f x)
  have a := e σ x
  rw [p,q] at a
  let k := coefficient W h (closed σ) f
  have b := (explicitCoeff1_mk (closed σ) _ k continuous_of_discreteTopology z).symm.trans a
  obtain ⟨r,w⟩ := mem_B1_iff.mp (H1pi_eq_iff.mp b)
  let t : closed σ := ⟨σ,mem_closed σ⟩
  have d : σ • r - r = f (z.val t) - y.val t := w t
  rw [trivial W h,sub_self,u,v] at d
  exact sub_eq_zero.mp d.symm

theorem endomorphisms (f : W.TorsionCoeff 2 →+ W.TorsionCoeff 2)
    (e : Commutes W h f) : f = 0 ∨ f = AddMonoidHom.id _ :=
  commutant W h f (read W h f e)

theorem identity_only (f : W.TorsionCoeff 2 ≃+ W.TorsionCoeff 2)
    (e : Commutes W h f.toAddMonoidHom) : ∀ x, f x = x :=
  no_extra W h f (read W h _ e)

#print axioms endomorphisms
#print axioms identity_only
end FourSelmer.Boundary
