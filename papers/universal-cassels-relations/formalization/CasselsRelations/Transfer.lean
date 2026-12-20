module

public import CasselsRelations.Restrictions
public import CasselsRelations.OldPlaces

@[expose] public section
/-! Conditional arithmetic transfer for Proposition 4.2.

The hypotheses below are pointwise. None asserts that the two forms can
be prescribed, or that infinitely many twists satisfy any prescription.
These quantifiers are proved using the prime constructions.
The actual Selmer and Cassels–Tate interpretation remains unformalized. -/
namespace CasselsRelations.Frame
open Primes LinearMap
noncomputable section

variable {I U : Type} [Fintype I] [AddCommGroup U] [Module F U]
variable {n r : ℕ}

/-- P records the two scalar pairings at a single twist D with the chosen
split basis. Its arguments are n, the frame, the split primes, D, F, F'₁. -/
abbrev ScalarData (I : Type) := (n : ℕ) → Tail n I → (Site n I → ℕ) →
  ℕ → Alt n → Alt n → Prop

def targetRep (q : Site n I → ℕ) (L : Tail n I) (x : Vec n) : ℤ :=
  scalar q 0 0 (embed L (x,0))

def sourceRep (q : Site n I → ℕ) (L : Tail n I) (x : Vec n) : ℤ :=
  let v := embed L (0,x)
  scalar q (dot (fun j => eps (q j)) v) 0 v

/-- The two pointwise arithmetic inputs used from Sections 2 and 4.
The sign in the source representative is the one from Section 2. -/
structure PairingLaws (o : Old I) (P : ScalarData I) : Prop where
  initial : ∀ {n L q D}, Aligned (n := n) o L q D → ∃ A K, P n L q D A K
  variation : ∀ {n L q D A K}, Aligned (n := n) o L q D → P n L q D A K →
    ∀ S, Batch (o.M*D) 0 S → FixedPlaces (o.M*D) (∏ l ∈ S, l) →
      Aligned o L q (D * ∏ l ∈ S, l) → ∀ A' K', P n L q (D * ∏ l ∈ S, l) A' K' →
      ∀ x y, (A.val x y + change S (targetRep q L x) (targetRep q L y) = A'.val x y) ∧
        (K.val x y + change S (sourceRep q L x) (sourceRep q L y) = K'.val x y)

variable {o : Old I} {P : ScalarData I} {L : Tail n I}

/-- Conditional inert-prime lemma on these split frames. The source
and target can be prescribed independently at the same parameter. -/
theorem prescribe_pair (laws : PairingLaws o P) (s : Seed o (request o L)) (A K : Alt n) :
    Set.Infinite {D | Aligned o L s.q D ∧ P n L s.q D A K} := by
  obtain ⟨A₀,K₀,h₀⟩ := laws.initial (aligned s)
  apply (infinite_adjustments s A₀ K₀ A K).mono
  rintro D ⟨_,S,rfl,batch,effect⟩
  have al := stable s batch
  have fixed := batch.old_places (dvd_trans (by decide : 8 ∣ 40) s.forty)
  obtain ⟨A',K',data⟩ := laws.initial al
  have move := laws.variation (aligned s) h₀ S batch fixed al A' K' data
  have ea : A' = A := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact (move x y).1.symm.trans (effect x y 0 0 0 0).1
  have ek : K' = K := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact (move x y).2.symm.trans (effect x y _ 0 _ 0).2
  rw [ea,ek] at data
  exact ⟨al,data⟩

variable {A : Flag U} {T : Family U}

/-- Pointwise input from the common exact sequence and Proposition 3.2.
Only the actual prime readings and the given reference form appear here.
The second and third restrictions are on J and J₀, respectively. -/
def Comparison (o : Old I) (P : ScalarData I) (B : Rows A I) (T : Family U) : Prop :=
  ∀ {n L q D G K}, Aligned (n := n) o L q D → P n L q D G K →
    ∀ {r} (a : Vec r →ₗ[F] Vec n), Function.Injective a → ker G.val = range a →
    ∃ S, T n r D S ∧ (S B.ref).1 = entry n K ∧
      (∀ u : ker B.parity, (S u.val).1 = ∑ p, B.m u p • primeKK o L q p) ∧
      (∀ u : A.J, (S u.val).2.1 = ∑ p, B.h u p • primeKH o L q a p) ∧
      (∀ u : A.J₀, (S u.val).2.2 = ∑ p, B.w u p • primeHH o L q a p)

def inClass (o : Old I) (T : Family U) : Family U :=
  fun n r D S => Admissible o D ∧ T n r D S

/-- Discharge the previous companion's whole infinite-supply input from
the two pointwise laws and the restriction formulas. -/
theorem supply (B : Rows A I) (laws : PairingLaws o P) (compare : Comparison o P B T) :
    ArithmeticInput B (bits o) (inClass o T) := by
  intro n r _ _ a L G ready base
  obtain ⟨s,_⟩ := seed o (request o L) 0
  obtain ⟨K,hK⟩ := entry_surjective n base
  apply (prescribe_pair laws s G K).mono
  rintro D ⟨al,data⟩
  obtain ⟨S,hs,href,h₁,h₂,h₃⟩ := compare al data a ready.injective ready.radical
  rw [read_KK s] at h₁
  rw [read_KH s] at h₂
  rw [read_HH s] at h₃
  exact ⟨S,⟨al.admissible,hs⟩,href.trans hK,h₁,h₂,h₃⟩

theorem proposition42 (B : Rows A I) (laws : PairingLaws o P)
    (compare : Comparison o P B T) : Realization A (inClass o T) :=
  realization B (bits o) (supply B laws compare)

/-- A direct application with the admissibility condition retained. -/
theorem simultaneous_twists [FiniteDimensional F U] (B : Rows A I)
    (laws : PairingLaws o P) (compare : Comparison o P B T)
    (le : r ≤ n) (ev : Even (n-r))
    (a : Module.finrank F U - Module.finrank F A.J ≤ n.choose 2)
    (b : Module.finrank F A.J - Module.finrank F A.J₀ ≤ n*r)
    (c : Module.finrank F A.J₀ - Module.finrank F A.J₁ ≤ r.choose 2) :
    (ExactAt (inClass o T) A.J₁ n r).Infinite :=
  simultaneous (proposition42 B laws compare) le ev a b c

end
end CasselsRelations.Frame
