import NUType

/-! Test arbitrary isomorphism classes of the whole four-group.
Under the order constraint there is no loss in testing j alone. -/
open Finset Filter Topology FourSelmer.GroupType FourSelmer.Pure FourSelmer.Natural
open FourSelmer.Sample FourSelmer.Walk FourSelmer.Sieve FourSelmer.Change FourSelmer.Gaussian
noncomputable section
open scoped Classical
namespace FourSelmer.Compare

def isoEvent (x : Row) (U : Set (ℕ × ℕ)) :=
  ∃ u j, (u,j) ∈ U ∧ Nonempty (x.S₄ ≃+ shape u j)

def decodeType (m j : ℕ) := (2*(m+1)-2*j,j)

theorem iso_iff {x : Row} {m : ℕ} (o : x.order=4^(m+1)) (U : Set (ℕ × ℕ)) :
    isoEvent x U ↔ decodeType m x.j ∈ U := by
  change Nat.card x.S₄=4^(m+1) at o
  have : Finite x.S₄ := Nat.finite_of_card_ne_zero (by rw [o];positivity)
  have e {u j : ℕ} (v : Nonempty (x.S₄ ≃+ shape u j)) :
      decodeType m x.j = (u,j) := by
    have a := o
    rw [Nat.card_congr v.some.toEquiv,shape_card,show (4:ℕ)=2^2 by decide,
      ←pow_mul,pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)] at a
    rw [decodeType,Row.j,double_index x.exponent v]
    congr 1;omega
  constructor
  · rintro ⟨u,j,d,v⟩
    rwa [e v]
  intro p
  obtain ⟨u,j,v⟩ := GroupType.decompose x.S₄ x.exponent
  exact ⟨u,j,(e v) ▸ p,v⟩

def whole (X : ℤ → Row) (sf : Bool) (H m : ℕ) (U : Set (ℕ × ℕ)) :=
  frequency (draws X sf H m) fun d => isoEvent (X d) U

def sparseType {I : Type} [Fintype I] (m : ℕ) (a : I → ℝ) (x : I → Row)
    (U : Set (ℕ × ℕ)) :=
  (∑ i, if (x i).order=4^(m+1) ∧ isoEvent (x i) U then a i else 0) / orderMass m a x

theorem whole_eq (X : ℤ → Row) (sf : Bool) (H m : ℕ) (U : Set (ℕ × ℕ)) :
    whole X sf H m U = lengthLaw X sf H m (decodeType m ⁻¹' U) := by
  rw [whole,lengthLaw,frequency,frequency]
  congr 3
  exact filter_congr fun _ h => iso_iff (draw_mem h).2 U

variable {I : Type} [Fintype I]

theorem sparse_eq (m : ℕ) (a : I → ℝ) (x : I → Row) (U : Set (ℕ × ℕ)) :
    sparseType m a x U = sparse m a x (decodeType m ⁻¹' U) := by
  rw [sparseType,sparse]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases o : (x i).order=4^(m+1)
  · simp only [iso_iff o,Set.mem_preimage]
  simp [o]

theorem same_distance (X : ℤ → Row) (sf : Bool) (H m : ℕ) (a : I → ℝ) (x : I → Row) :
    variation (whole X sf H m) (sparseType m a x) =
      variation (lengthLaw X sf H m) (sparse m a x) := by
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨U,rfl⟩
    exact ⟨decodeType m ⁻¹' U,by dsimp only; rw [whole_eq,sparse_eq]⟩
  rintro ⟨U,rfl⟩
  exact ⟨Prod.snd ⁻¹' U,by dsimp only; rw [whole_eq,sparse_eq];rfl⟩

#print axioms iso_iff
#print axioms same_distance
end FourSelmer.Compare
