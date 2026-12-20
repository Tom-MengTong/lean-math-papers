module

public import CasselsArithmetic.ReducedCoordinates

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open QuotientAddGroup
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] (τ : Places)
  {T : W.toAffine.Point} (t : OnlyTwo (W := W) T)

/-- The pure ordinary group, expressed independently of an isogeny.
The argument m permits a degree known to equal two by proof. -/
abbrev Ordinary (m : ℕ) (d : m = 2) :=
  let hu : IsUnit (m : ℚ) := by rw [d];exact two_unit ℚ
  let b : W.selmerGroup (L := Loc) τ m :=
    ⟨W.kummerMap m hu T,W.kummerMap_mem_selmerGroup (L := Loc) τ hu T⟩
  (W.selmerGroup (L := Loc) τ m) ⧸ pairSub b (by
    apply Subtype.ext
    change W.kummerMap m hu T + W.kummerMap m hu T = 0
    rw [← map_add,t.2.1,map_zero])

theorem ordinary_transfer (n m : ℕ) (e : m = 2)
    (h : ∃ l : Vec n →+ Ordinary τ t m e, Function.Injective l) :
    ∃ l : Vec n →+ Ordinary τ t 2 rfl, Function.Injective l := by
  subst m
  exact h

theorem transfer_ker {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (l : A →+ B) (i : B →+ C) (N : AddSubgroup B) (e : i.ker = N)
    (h : Function.Injective ((mk' N).comp l)) :
    Function.Injective ((mk' i.ker).comp l) := by
  subst N
  exact h

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

/-- The left scalar coordinates give n independent classes in the
ordinary two-Selmer group of X modulo the Kummer class of T. -/
theorem Good.ordinary_lower (h : Good r D) (c : Certified r o.d)
    (s : Aligned o L f D) (e : covered o r) :
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ l : Vec n →+ Ordinary (W := Xcurve r D) τ (T := rationalT r D) h.only_two.2 2 rfl,
      Function.Injective l := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,_,_,_,_,p,⟨l,_,hl⟩,_⟩ := h.reduced_coordinates c s e τ
  obtain ⟨_,ker,_,_,inj,_⟩ := p
  let i := ψ.selmerGroupToTorsion (L := Loc) τ
  have u : Function.Injective ((mk' i.ker).comp l) :=
    transfer_ker l i _ ker hl
  apply ordinary_transfer (W := Xcurve r D) τ (T := rationalT r D) h.only_two.2 n ψ.degree d
  exact ⟨(pureInclusion i (middle (L := Loc) ψ τ d (rationalT r D))
    (middle_twice (L := Loc) ψ τ d h.only_two.2)).comp ((mk' i.ker).comp l),inj.comp u⟩

end
end CasselsRelations.Arith
