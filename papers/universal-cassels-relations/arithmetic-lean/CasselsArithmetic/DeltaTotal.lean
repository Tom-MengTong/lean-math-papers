module

public import CasselsArithmetic.DeltaSupport
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Real

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
open Primes CasselsRelations.Frame
variable {r s t : Row} {D : ℕ} {g : Closure}
  [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic] [(Xcurve t D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {q : Site n I → ℕ}
  (h : Good r D) (k : Good s D) (l : Good t D) (hg : g^2 = 5)
  (al : Aligned o L q D) (cr : Certified r o.d) (cs : Certified s o.d) (ct : Certified t o.d)
  (wr : covered o r) (ws : covered o s) (wt : covered o t) (τ : Places)
local notation "X" => Xcurve r D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2

/-- Include the real invariant even when neither individual real class splits. -/
def infinity : Br (Loc .real) →+ AddCircle (1:ℚ) := realInv

def total (c : MS.LocalBr) : AddCircle (1:ℚ) :=
  infinity (c .real) + ∑ᶠ p, MS.finiteInv c p

theorem split_total {c : MS.LocalBr} {z : AddCircle (1:ℚ)} (e : MS.Total c z) : total c = z := by
  rw [total,e.real,map_zero,zero_add,e.sum]

theorem total_sub {c d : MS.LocalBr} (u : Function.HasFiniteSupport (MS.finiteInv c))
    (v : Function.HasFiniteSupport (MS.finiteInv d)) :
    total c - total d = total (fun i => c i - d i) := by
  have p (a : Nat.Primes) :
      MS.finiteInv c a - MS.finiteInv d a = MS.finiteInv (fun i => c i - d i) a := by
    let _ : Fact a.val.Prime := ⟨a.property⟩
    exact (map_sub (invMap ℚ_[a.val]) _ _).symm
  rw [total,total,total,map_sub,add_sub_add_comm,← finsum_sub_distrib u v]
  simp_rw [p]

def Relative (x y : S) (a : AddCircle (1:ℚ)) : Prop :=
  ∃ c, Profile h k l hg τ x y c ∧ total c = a

include al cr cs ct wr ws wt in
theorem relative_unique (x y : S) : ∃! a, Relative h k l hg τ x y a := by
  obtain ⟨c,i,u⟩ := profile_unique h k l hg al cr cs ct wr ws wt τ x y
  refine ⟨total c,⟨c,i,rfl⟩,?_⟩
  rintro _ ⟨d,j,rfl⟩
  rw [u d j]

/-- A common local raised cochain and correction at each place. The
correction can in particular be the restriction of a global one.
This predicate imposes no vanishing at infinity. -/
def Joint (x y : S) (c d : MS.LocalBr) : Prop :=
  ∀ v, ∃ (z w : Z1 (AbsoluteGaloisGroup (Loc v)) ((X⁄(Loc v)).TorsionCoeff 2))
    (f : Raised z) (κ : AbsoluteGaloisGroup (Loc v) × AbsoluteGaloisGroup (Loc v) → UnitsCoeff (Loc v))
    (a b : Lift z) (γ η : Z2 (AbsoluteGaloisGroup (Loc v)) (UnitsCoeff (Loc v))),
      Rep τ x v z ∧ Rep τ y v w ∧
      corrected f w κ (localize (τ v) (rows h k hg)) a γ ∧
      corrected f w κ (localize (τ v) (rows h l hg)) b η ∧
      unitsRepH2Equiv _ (H2pi _ _ γ) = c v ∧ unitsRepH2Equiv _ (H2pi _ _ η) = d v

theorem joint_profile {x y : S} {c d : MS.LocalBr} (j : Joint h k l hg τ x y c d) :
    Profile h k l hg τ x y (fun v => c v - d v) := by
  intro v a b u w
  obtain ⟨z,z',f,κ,i,j',γ,η,r,r',g,g',ec,ed⟩ := j v
  dsimp only
  rw [← ec,← ed]
  exact (agrees g g').congr (Eq.trans r (Eq.symm u)) (Eq.trans r' (Eq.symm w))

theorem joint_sum {x y : S} {c d : MS.LocalBr} (j : Joint h k l hg τ x y c d)
    (u : Function.HasFiniteSupport (MS.finiteInv c))
    (v : Function.HasFiniteSupport (MS.finiteInv d)) :
    Relative h k l hg τ x y (total c - total d) :=
  ⟨_,joint_profile h k l hg τ j,(total_sub u v).symm⟩

end Delta
end
end CasselsRelations.Arith
