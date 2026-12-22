import CasselsArithmetic.PadicMultiples
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Real

/-! The extra binary coordinate at 2 cannot be discarded. We only need
the lower bound for the index, so nontriviality of O/2 suffices. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith Classical
open NumberField IsDedekindDomain
namespace FourSelmer.Patch

theorem index_equiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.index =
      (nsmulAddMonoidHom (α := B) m).range.index := by
  rw [←AddSubgroup.index_map_equiv _ e]
  congr 1
  ext b
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨e a,(map_nsmul e m a).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := e.surjective y
    exact ⟨_,⟨a,rfl⟩,map_nsmul e m a⟩

theorem factor_two {A : Type} [CommRing A] (x : A) (k : ¬ IsUnit x)
    (f : 0 < 4 * Nat.card (A ⧸ Ideal.span {x})) :
    8 ≤ 4 * Nat.card (A ⧸ Ideal.span {x}) := by
  let _ : Nontrivial (A ⧸ Ideal.span {x}) :=
    Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp k)
  let _ : Finite (A ⧸ Ideal.span {x}) :=
    Nat.finite_of_card_ne_zero (fun e => by rw [e,mul_zero] at f; exact lt_irrefl _ f)
  let _ := Fintype.ofFinite (A ⧸ Ideal.span {x})
  rw [Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_left 4 Fintype.one_lt_card

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
private abbrev v₂ : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R:=𝓞 ℚ)).symm ⟨2,Nat.prime_two⟩

theorem dyadic_nonunit : ¬IsUnit ((2 : ℕ) : (v₂).adicCompletionIntegers ℚ) := by
  let v := v₂
  have h : (↑(2:ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    have e : Rat.HeightOneSpectrum.natGenerator v = 2 :=
      congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
        ⟨2,Nat.prime_two⟩)
    let f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    have k := (Rat.HeightOneSpectrum.natGenerator_dvd_iff v (n:=2)).mp (by rw [e])
    obtain ⟨x,hx,i⟩ := (Ideal.mem_map_iff_of_surjective f f.surjective).mp k
    rwa [← f.injective (show f x = f ((2:ℕ) : 𝓞 ℚ) from i.trans (map_natCast f 2).symm)]
  have j := mt (HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff (K:=ℚ)
    v ((2:ℕ) : 𝓞 ℚ)).mp (not_not.mpr h)
  rwa [map_natCast] at j

theorem dyadic_index (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (n : Nat.card (AddSubgroup.torsionBy (W⁄ℚ_[2]).toAffine.Point (↑(2:ℕ))) = 4)
    (p : 0 < (nsmulAddMonoidHom (α := (W⁄ℚ_[2]).toAffine.Point) 2).range.index) :
    8 ≤ (nsmulAddMonoidHom (α := (W⁄ℚ_[2]).toAffine.Point) 2).range.index := by
  let v := v₂
  let _ : Algebra ℚ (v.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let i := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨2,Nat.prime_two⟩).toAlgEquiv
  let e := Point.mapEquiv W i
  have h : Nat.card (Submodule.torsionBy ℤ (W⁄(v.adicCompletion ℚ)).toAffine.Point (↑(2:ℕ))) = 4 :=
    (Nat.card_congr (AddEquiv.torsionByCongr e (↑(2:ℕ))).toEquiv).symm.trans n
  have q := (W⁄(v.adicCompletion ℚ)).index_range_nsmul_eq_natCard_torsionBy_mul v
    (show (↑(2:ℕ) : 𝓞 ℚ) ≠ 0 by norm_num)
  rw [h] at q
  have t := (index_equiv e 2).trans q
  rw [t] at p ⊢
  exact factor_two _ dyadic_nonunit p

#print axioms dyadic_index
end FourSelmer.Patch
