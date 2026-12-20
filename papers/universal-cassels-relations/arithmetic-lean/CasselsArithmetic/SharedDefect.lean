module

public import CasselsArithmetic.DefectPresentation
public import CasselsArithmetic.Many

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open QuotientAddGroup
variable {n : ℕ}

/-- A common subgroup H records both the number of ordinary classes and
the quotient on the Sha side. The last map is onto, with kernel H. -/
def Shared (r : Row) (D : ℕ) (τ : Places) (H : AddSubgroup (Vec n)) : Prop :=
  ∃ h : Good r D,
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    Nat.card (Ordinary (W := Xcurve r D) τ (T := rationalT r D) h.only_two.2 2 rfl) =
      2^n * Nat.card H ∧
    ∃ ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine,
    ∃ d : ψ.degree = 2, Nonempty ((Vec n ⧸ H) ≃+ ShaDefect ψ τ d) ∧
      ∃ p : Vec n →+ ShaDefect ψ τ d, Function.Surjective p ∧ p.ker = H

theorem size_from_kernel {Q : Type} [AddCommGroup Q] (p : Vec n →+ Q)
    (s : Function.Surjective p) (b : ℕ) (e : b * Nat.card Q = 2^(2*n)) :
    b = 2^n * Nat.card p.ker := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective s
  rw [card_vec] at h
  have pos : 0 < Nat.card Q := by
    by_contra! t
    have l := Nat.eq_zero_of_le_zero t
    rw [l,mul_zero] at h
    exact (by positivity : 0 < (2:ℕ)^n).ne h
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [e,mul_assoc,h,two_mul,pow_add]

variable {I : Type} [Fintype I] {o : Old I} {L : Tail n I} {f : Site n I → ℕ} {D : ℕ}

set_option maxHeartbeats 950000 in
theorem shared_defect (a : Aligned o L f D) (τ : Places) :
    ∃ H : AddSubgroup (Vec n), ∀ r : Row, Certified r o.d → covered o r →
      Shared r D τ H ∧
      ∀ h : Good r D, let _ : (Xcurve r D).IsElliptic := h.elliptic.2
                      ∀ x, x ∈ H ↔ admitsLift L f (liftSpace r D τ) x := by
  by_cases e : ∃ r, Certified r o.d ∧ covered o r
  case neg =>
    exact ⟨⊥,fun r c v => (e ⟨r,c,v⟩).elim⟩
  obtain ⟨s,b,w⟩ := e
  have k := good_certified b a.admissible.1
  let _ : (Xcurve s D).IsElliptic := k.elliptic.2
  let _ : (model (coeffA s D) (coeffB s D)).IsElliptic := k.elliptic.1
  obtain ⟨_,_,q,_,_,test⟩ := k.defect_presentation b a w τ
  refine ⟨q.ker,fun r c v => ?_⟩
  have h := good_certified c a.admissible.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  obtain ⟨ψ,d,p,sz,sur,t⟩ := h.defect_presentation c a v τ
  obtain ⟨g,hg⟩ := IsAlgClosed.exists_pow_nat_eq (5:Closure) (show 0 < 2 by decide)
  have common := common_lift_space h k hg a c b v w τ
  have eq : p.ker = q.ker := by
    ext x
    rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,t,test,common]
  refine ⟨⟨h,?_,ψ,d,⟨(quotientAddEquivOfEq eq.symm).trans
    (quotientKerEquivOfSurjective p sur)⟩,p,sur,eq⟩,fun _ x => ?_⟩
  · rw [← eq]
    exact size_from_kernel (n := n) (Q := ShaDefect ψ τ d) p sur
      (Nat.card (Ordinary (W := Xcurve r D) τ (T := rationalT r D) h.only_two.2 2 rfl)) sz
  · rw [AddMonoidHom.mem_ker,test,common]

/-- Infinitely many simultaneous instances for any fixed frame size. -/
theorem many_shared (o : Old I) (n : ℕ) :
    Set.Infinite {D | Admissible o D ∧
      ∀ τ : Places, ∃ H : AddSubgroup (Vec n), ∀ r : Row, Certified r o.d → covered o r →
        Shared r D τ H} := by
  let L : Tail n I := 0
  apply (unbounded_seeds o (request o L)).mono
  rintro D ⟨s,rfl,hD⟩
  refine ⟨hD,fun τ => ?_⟩
  obtain ⟨H,h⟩ := shared_defect (aligned s) τ
  exact ⟨H,fun r c v => (h r c v).1⟩

end
end CasselsRelations.Arith
