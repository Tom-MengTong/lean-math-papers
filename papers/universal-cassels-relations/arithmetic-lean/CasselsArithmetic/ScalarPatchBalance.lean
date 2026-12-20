module

public import CasselsArithmetic.ScalarPatchSize

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarPatch
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Balance
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I} {J : Type} [Fintype J] {q l : J → ℕ}
  [(Xcurve r D).IsElliptic] [(model (coeffA r D) (coeffB r D)).IsElliptic]
  (h : Good r D) (c : Certified r o.d) (a : Admissible o D) (s : Atlas.Split D q l) (v : covered o r)
  (φ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (e : φ.degree = 2)

local notation "L₀" => φ.selmerGroup (L := Loc) τ
local notation "R" => φ.dual.selmerGroup (L := Loc) τ

include h c a v s e in
theorem equal_orders :
    Finite L₀ ∧ Finite R ∧ Nat.card R = Nat.card L₀ := by
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  obtain ⟨η,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (φ.natCard_kerCoeff_eq_degree.trans e) (natCard_kummerCoeff (two_unit ℚ))
  have e' := φ.degree_dual.trans e
  obtain ⟨ξ,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (φ.dual.natCard_kerCoeff_eq_degree.trans e') (natCard_kummerCoeff (two_unit ℚ))
  have f := isogeny_five (V := Xcurve r D) φ e h.only_two.1 i (k := (r.W:ℚ)^2*D)
    (by unfold coeffB;ring)
  have f' := isogeny_five (V := (model (coeffA r D) (coeffB r D))) (a := -2*coeffA r D) (b := coeffT r D)
    φ.dual e' h.only_two.2 j (k := 4*(r.N.natAbs:ℚ)*D) (by unfold coeffT;ring)
  obtain ⟨n,k,b,ik,ib,hk,hb⟩ := pair_bases s
  obtain ⟨m₁,m₂⟩ := Flexible.exhausted h c a v s
  have localIff := Flexible.local_iff h c a v s
  obtain ⟨_,_,u,_⟩ := reduced (V := Xcurve r D) φ τ h.only_two.1 s.sp e i f m₁ k ik
    (dot (eps ∘ q)) (by intros;simp [dot,mul_add,Finset.sum_add_distrib]) (by
      intro w tag
      rw [(localIff w tag).2]
      exact and_congr_right fun eq => eq.symm ▸ hk w)
  obtain ⟨_,_,z,_⟩ := reduced (V := (model (coeffA r D) (coeffB r D))) (a := -2*coeffA r D) (b := coeffT r D)
    φ.dual τ h.only_two.2 s.sp e' j f' m₂ b ib (fun _ => 0) (by intros;simp) (by
      intro w tag
      rw [(localIff w tag).1]
      exact and_congr_right fun eq => eq.symm ▸ hb w)
  have tseq := marked_sequence (L := Loc) φ τ e h.only_two.2 h.only_two.1
  have non := tseq.2.2.2.1
  rw [tseq.2.2.1] at non
  have m : Nat.card L₀ = 2 * 2^n :=
    (unreduced _ (connecting_twice (L := Loc) φ τ h.only_two.1) tseq.1).trans
      (congrArg (2 * ·) ((Nat.card_congr u.toEquiv).symm.trans (card_vec n)))
  have t : Nat.card R = 2 * 2^n :=
    (unreduced _ (connecting_twice (L := Loc) φ.dual τ h.only_two.2) non).trans
      (congrArg (2 * ·) ((Nat.card_congr z.toEquiv).symm.trans (card_vec n)))
  exact ⟨Nat.finite_of_card_ne_zero (by rw [m];positivity),
    Nat.finite_of_card_ne_zero (by rw [t];positivity),t.trans m.symm⟩

end ScalarPatch
end
end CasselsRelations.Arith
