module

public import CasselsArithmetic.BalanceSpaces
public import CasselsArithmetic.BalanceReduced
public import CasselsArithmetic.DefectPresentation

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Balance
open Primes CasselsRelations.Frame
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => model (-2*coeffA r D) (coeffT r D)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000

open Isogeny.Hom (ofIsogeny)
include c a v s

/-- The two normalized groups have the same size. Without any
alignment or restriction on the twist primes the defect is finite
and multiplying by its order gives the square of this common size. -/
theorem square_order (τ : Places) :
    let _ : (Y).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ ψ : Isogeny (Xcurve r D).toAffine (Y).toAffine, ∃ d : ψ.degree = 2,
    ∃ n : ℕ, Nat.card (Ordinary (W := Xcurve r D) τ (T := rationalT r D) h.only_two.2 2 rfl) *
      Nat.card (ShaDefect ψ τ d) = 2^(2*n) := by
  dsimp only
  let _ : (Y).IsElliptic := h.elliptic.1
  let _ : (X).IsElliptic := h.elliptic.2
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,_⟩ := h.pure (L := Loc) τ
  change Isogeny (Xcurve r D).toAffine (Y).toAffine at ψ
  obtain ⟨η,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.natCard_kerCoeff_eq_degree.trans d) (natCard_kummerCoeff (two_unit ℚ))
  have d' := ψ.degree_dual.trans d
  obtain ⟨ξ,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.dual.natCard_kerCoeff_eq_degree.trans d') (natCard_kummerCoeff (two_unit ℚ))
  have f := isogeny_five (V := Xcurve r D) ψ d h.only_two.1 i (k := (r.W:ℚ)^2*D)
    (by unfold coeffB;ring)
  have f' := isogeny_five (V := Y) (a := -2*coeffA r D) (b := coeffT r D)
    ψ.dual d' h.only_two.2 j (k := 4*(r.N.natAbs:ℚ)*D) (by unfold coeffT;ring)
  obtain ⟨n,k,b,ik,ib,hk,hb⟩ := pair_bases s
  obtain ⟨m₁,m₂⟩ := Flexible.exhausted h c a v s
  have e := Flexible.local_iff h c a v s
  obtain ⟨_,_,u,_⟩ := reduced (V := Xcurve r D) ψ τ h.only_two.1 s.sp d i f m₁ k ik
    (dot (eps ∘ q)) (by intros;simp [dot,mul_add,Finset.sum_add_distrib]) (by
      intro w A
      rw [(e w A).2]
      exact and_congr_right fun eq => eq.symm ▸ hk w)
  obtain ⟨_,_,z,_⟩ := reduced (V := Y) (a := -2*coeffA r D) (b := coeffT r D)
    ψ.dual τ h.only_two.2 s.sp d' j f' m₂ b ib (fun _ => 0) (by intros;simp) (by
      intro w A
      rw [(e w A).1]
      exact and_congr_right fun eq => eq.symm ▸ hb w)
  refine ⟨ψ,d,n,?_⟩
  have sz := sha_size ψ τ d h.only_two.2 h.only_two.1
  rw [← card_ordinary_two (W := Xcurve r D) (T := rationalT r D) τ h.only_two.2 d,
    two_mul,pow_add]
  exact sz.trans (congrArg₂ (· * ·) ((Nat.card_congr u.toEquiv).symm.trans (card_vec n))
    ((Nat.card_congr z.toEquiv).symm.trans (card_vec n)))

end Balance
end
end CasselsRelations.Arith
