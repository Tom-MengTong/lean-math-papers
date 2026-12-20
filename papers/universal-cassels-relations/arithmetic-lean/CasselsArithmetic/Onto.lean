module

public import CasselsArithmetic.RemoveFive

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {a b : ℚ} [(model a b).IsElliptic] {V : WeierstrassCurve ℚ} [V.IsElliptic]
    (φ : Isogeny V.toAffine (model a b).toAffine) (τ : Places)
    (t : OnlyTwo (W := model a b) (torsionT a b))
    (η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2)
    {J : Type} [Fintype J] {q : J → ℕ} {n : ℕ}

variable (w : Vec n → J → F) (a₀ : Vec n → F)

def FullFamily (q : J → ℕ) : Prop :=
  ∃ l : Vec n →+ φ.selmerGroup (L := Loc) τ,
    (∀ x, ∃ u : ℚˣ, (u:ℚ) = scalar q (a₀ x) 0 (w x) ∧ readSel φ τ η (l x) = value u) ∧
    ∃ f : Vec n ≃+ Reduced φ τ t, ∀ x, f x = (l x : Reduced φ τ t)

set_option maxHeartbeats 550000 in
theorem full_family (d : φ.degree = 2) (i : Function.Bijective η)
    (m : marksFive φ η) (support : Exhausts q a b)
    (p : PureFamily φ τ t η w a₀ q)
    (back : ∀ A v, everywhere a b (scalar q A 0 v) → ∃ x, w x = v ∧ a₀ x = A) :
    FullFamily φ τ t η w a₀ q := by
  obtain ⟨l,h,inj⟩ := p
  let f := (mk' (pairSub (connecting (L := Loc) φ τ (torsionT a b))
    (connecting_twice (L := Loc) φ τ t))).comp l
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨c,hy,A,v,u,e,k⟩ := strip_five φ τ t η d i m support y
    have test := (selmer_places φ d t i τ e (c := c.val) k).mp c.property
    obtain ⟨x,hx,ha⟩ := back A v test
    obtain ⟨u',eu,ex⟩ := h x
    have eq : u' = u := Units.ext (by rw [eu,hx,ha,e])
    have l_eq : l x = c := readSel_inj φ τ η i
      (ex.trans ((congrArg value eq).trans k.symm))
    exact ⟨x,(congrArg (fun z : φ.selmerGroup (L := Loc) τ => (z : Reduced φ τ t)) l_eq).trans hy⟩
  exact ⟨l,h,AddEquiv.ofBijective f ⟨inj,onto⟩,fun _ => rfl⟩

end
end CasselsRelations.Arith
