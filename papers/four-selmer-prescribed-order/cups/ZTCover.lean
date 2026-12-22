import ZTTable

/-! A finite-table sufficient condition for exactness, formulated directly
for the two-torsion plane. The same Selmer group occurs on both sides of
the cover count; there is no isogeny balance hypothesis. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FourSelmer.Patch
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
open Delta Plane LiftFour QuotientAddGroup MiddlePatch Filter
variable (X : WeierstrassCurve ℚ) [X.IsElliptic] (ρ : Places) (P : Finset Nat.Primes)
local notation "A" => X.selmerGroup (L:=Loc) ρ 2

def Enough : Prop := ∀ y : A, (∀ p ∈ P, X.torsionRes (ρ (fp p)) 2 y.val = 0) → y = 0

theorem identical (x y : Coh X 2)
    (a : confined X P (spread X ρ x)) (b : confined X P (spread X ρ y))
    (e : pack X P (spread X ρ x) = pack X P (spread X ρ y)) : x - y ∈ A := by
  apply (X.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L:=Loc) ρ (two_unit ℚ)).mpr
  intro v
  rw [map_sub]
  exact same X P _ _ a b e v

theorem cover [Finite (X.selmerGroup (L:=Loc) ρ 2)] [Finite (Table X P)]
    {T : Type} [Nonempty T] [Finite T] (enough : Enough X ρ P)
    (size : Nat.card (Table X P) ≤ Nat.card T) (g : T → Coh X 2) (i : Function.Injective g)
    (j : ∀ t, confined X P (spread X ρ (g t)))
    (w : Errors X) (c : confined X P w) (k : Orthogonal ρ w) : Global ρ w := by
  obtain ⟨t,h⟩ := BinaryCount.cover A (read X ρ P) (two X P)
    (separates X ρ P enough) size le_rfl g i (fun z => pack X P (spread X ρ z))
    (fun t => silent X ρ P _ (j t) (reciprocal ρ (g t)))
    (fun t s => identical X ρ P _ _ (j t) (j s)) _ (silent X ρ P w c k)
  exact ⟨g t,same X P _ _ c (j t) h.symm⟩

theorem eventually_confined (w : Errors X) (r : Restricted w) :
    ∃ S : Finset Nat.Primes, ∀ P, S ⊆ P → confined X P w := by
  have f := eventually_cofinite.mp r
  exact ⟨f.toFinset,fun _ h p e => by
    by_contra i
    exact e (h (f.mem_toFinset.mpr i))⟩

theorem exact_of_tables [Finite (X.selmerGroup (L:=Loc) ρ 2)]
    (s : Finset Nat.Primes)
    (tables : ∀ P : Finset Nat.Primes, s ⊆ P →
      Finite (Table X P) ∧ Enough X ρ P ∧ ∃ (T : Type) (_ : Nonempty T) (_ : Finite T),
        Nat.card (Table X P) ≤ Nat.card T ∧ ∃ g : T → Coh X 2,
          Function.Injective g ∧ ∀ t, confined X P (spread X ρ (g t))) :
    LiftFour.Exact X ρ := by
  intro w r k
  obtain ⟨S,u⟩ := eventually_confined X w r
  obtain ⟨fin,e,T,n,f,b,g,i,j⟩ := tables (s ∪ S) Finset.subset_union_left
  exact cover X ρ _ e b g i j w (u _ Finset.subset_union_right) k

#print axioms cover
#print axioms exact_of_tables
end FourSelmer.Patch
