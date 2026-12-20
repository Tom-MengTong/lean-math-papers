module

public import CasselsArithmetic.RationalPlaces
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.NSmul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open NumberField IsDedekindDomain

/-- Transport the multiplication index and the size of the torsion
subgroup along the same group equivalence. -/
theorem index_transport {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (m : ℕ)
    (h : (nsmulAddMonoidHom (α := B) m).range.index =
      Nat.card (Submodule.torsionBy ℤ B m)) :
    (nsmulAddMonoidHom (α := A) m).range.index = Nat.card (AddSubgroup.torsionBy A m) := by
  have k : (nsmulAddMonoidHom (α := A) m).range.map (e : A →+ B) =
      (nsmulAddMonoidHom (α := B) m).range := by
    ext b
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨e a,(map_nsmul e m a).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := e.surjective y
      exact ⟨_,⟨a,rfl⟩,map_nsmul e m a⟩
  rw [← AddSubgroup.index_map_equiv _ e, k, h]
  have g : (AddSubgroup.torsionBy A m).map (e : A →+ B) = AddSubgroup.torsionBy B m := by
    ext b
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact AddSubgroup.torsionBy.nsmul_iff.mpr ((map_nsmul e m x).symm.trans
        ((congrArg e (AddSubgroup.torsionBy.nsmul_iff.mp hx)).trans (map_zero e)))
    · intro hb
      obtain ⟨x,rfl⟩ := e.surjective b
      exact ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr (e.injective ((map_nsmul e m x).trans
        ((AddSubgroup.torsionBy.nsmul_iff.mp hb).trans (map_zero e).symm))), rfl⟩
  have q := Nat.card_congr ((AddSubgroup.torsionBy A m).equivMapOfInjective
    (e : A →+ B) e.injective).toEquiv
  rw [g] at q
  exact q.symm

set_option maxHeartbeats 1000000 in
theorem padic_index (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [hp : Fact p.Prime]
    {m : ℕ} (h : ¬ p ∣ m) :
    (nsmulAddMonoidHom (α := (W⁄ℚ_[p]).toAffine.Point) m).range.index =
      Nat.card (AddSubgroup.torsionBy (W⁄ℚ_[p]).toAffine.Point m) := by
  let q : Nat.Primes := ⟨p,hp.out⟩
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q
  let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  have k : (m : 𝓞 ℚ) ∉ v.asIdeal := by
    intro hm
    have u : Rat.HeightOneSpectrum.natGenerator v ∣ m := by
      apply (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr
      simpa only [map_natCast] using Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hm
    have e : Rat.HeightOneSpectrum.natGenerator v = p :=
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) |>.apply_symm_apply q)
    exact h (e ▸ u)
  let i := (Padic.adicCompletionEquiv (𝓞 ℚ) q).toAlgEquiv
  exact index_transport (WeierstrassCurve.Affine.Point.mapEquiv W i) m
    ((W⁄(v.adicCompletion ℚ)).index_range_nsmul_eq_natCard_torsionBy v k)

end
end CasselsRelations.Arith
