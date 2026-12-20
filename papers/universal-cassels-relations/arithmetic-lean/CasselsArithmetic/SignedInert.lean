module

public import CasselsArithmetic.TwistInert
public import CasselsArithmetic.InertImage

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


abbrev E (r : Row) (D : ℕ) := model (coeffA r D) (coeffB r D)
variable {r : Row} {D : ℕ} [(E r D).IsElliptic] {K : Type} [Field K] [CharZero K]
    [DecidableEq K]
abbrev mark (r : Row) (D : ℕ) [(E r D).IsElliptic] (K : Type) [Field K] [CharZero K]
    [DecidableEq K] := ordMap (E r D) K (localT (coeffA r D) (coeffB r D) K)
abbrev read (r : Row) (D : ℕ) [(E r D).IsElliptic] (K : Type) [Field K] [CharZero K]
    [DecidableEq K] := readT (coeffA r D) (coeffB r D) K

theorem marked :
    ∃ v : Kˣ, (v:K) = 5 ∧ read r D K (mark r D K) = value v :=
  project_zero (a := coeffA r D) (b := coeffB r D)
    (k := (r.W:K)^2*D) (by unfold coeffB;push_cast;ring)

variable {I : Type} [Fintype I] {o : Old I} {n : ℕ} {L : Tail n I}
  {f : Site n I → ℕ} {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]

theorem inert (h : Good r D) (c : Certified r o.d) (s : Aligned o L f D)
    (e : covered o r) (odd : 2 < p) (ns : ¬IsSquare (5:ZMod p)) :
    ∀ z, z ∈ (ordMap (E r D) R).range ↔ z = 0 ∨ z = mark r D R := by
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  have np : p ≠ 5 := by intro eq;subst p;exact ns ⟨0,by simpa using ZMod.natCast_self 5⟩
  have out : ∀ i, p ≠ f i := by
    intro i hi
    obtain ⟨_,m⟩ := (s.split p Fact.out).mpr ⟨i,hi.symm⟩
    exact ns (by simpa using nb_zero.mp m)
  have l : scalarLine (-2*coeffA r D) (coeffT r D) R :=
    fun z a => inert_line odd ns ((off_parity h c s e np out z).2 a)
  have u : scalarLine (coeffA r D) (coeffB r D) R :=
    fun z a => inert_line odd ns ((off_parity h c s e np out z).1 a)
  obtain ⟨φ,d,_⟩ := h.quotient
  change Isogeny (model (coeffA r D) (coeffB r D)).toAffine (Xcurve r D).toAffine at φ
  have cmp := same_lift (a := -2*coeffA r D) (b := coeffT r D)
    (a' := coeffA r D) (b' := coeffB r D) φ.dual (φ.degree_dual.trans d)
    h.only_two.2 h.only_two.1 l (k := 4*(r.N.natAbs:R)*D) (by unfold coeffT;push_cast;ring)
  intro z
  constructor
  · rintro ⟨P,rfl⟩
    rcases u.point (k := (r.W:R)^2*D) (by unfold coeffB;push_cast;ring) P with eq|eq
    · exact Or.inl ((cmp P 0 (by rw [eq];simp [project])).trans (map_zero _))
    exact Or.inr (cmp P _ eq)
  · rintro (rfl|rfl)
    · exact ⟨0,map_zero _⟩
    exact ⟨_,rfl⟩

end Signed
end
end CasselsRelations.Arith
