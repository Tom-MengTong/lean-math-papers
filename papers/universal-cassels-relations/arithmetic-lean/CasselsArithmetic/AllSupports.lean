module

public import CasselsArithmetic.Squarefree

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

theorem off_parity (g : Good r D) (c : Certified r o.d) (s : Aligned o L f D)
    (e : covered o r) (np : p ≠ 5) (out : ∀ i, p ≠ f i) (z : R) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
    (hit (coeffA r D) (coeffB r D) z → EvenVal z) ∧
    (hit (-2*coeffA r D) (coeffT r D) z → EvenVal z) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
  by_cases h : p = 2
  · subst p
    exact two_parity g c ((s.admissible.2.2.of_dvd o.dvd).trans o.class40) z
  have odd : 2 < p := by have := (Fact.out : p.Prime).two_le;omega
  by_cases d : p ∣ D
  · exact inert_both g s e odd np d out z
  exact outside_both g c s e odd np d z

def Exhausts {J : Type} [Fintype J] (q : J → ℕ) (a b : ℚ) [(model a b).IsElliptic] : Prop :=
  ∀ z : ℤ, Squarefree z.natAbs → everywhere a b z → ∃ (i k : F) (w : J → F),
    z = scalar q i k w

omit [Fact p.Prime] in
theorem all_supports (g : Good r D) (c : Certified r o.d) (s : Aligned o L f D)
    (e : covered o r) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
    Exhausts f (coeffA r D) (coeffB r D) ∧ Exhausts f (-2*coeffA r D) (coeffT r D) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
  obtain ⟨u,t⟩ := from_aligned s
  exact ⟨fun z sf h => supported t sf fun p _ np out =>
      (off_parity g c s e np out (z:ℚ_[p])).1 (h.2 p),
    fun z sf h => supported t sf fun p _ np out =>
      (off_parity g c s e np out (z:ℚ_[p])).2 (h.2 p)⟩

end
end CasselsRelations.Arith
