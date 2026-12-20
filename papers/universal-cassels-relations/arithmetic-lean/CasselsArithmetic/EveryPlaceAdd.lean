module

public import CasselsArithmetic.EveryPlaceProfile

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace EveryPlace
open Primes CasselsRelations.Frame Delta
variable {r s : Row} {D : ℕ} {g : Closure}
  [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
  {I : Type} [Fintype I] {o : Old I}
  (h : Good r D) (k : Good s D) (hg : g^2 = 5)
  (a : Admissible o D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s) (τ : Places)
local notation "X" => Xcurve r D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "into" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

/-- A binary comparison defined by the sum of the differences of local
lifts. Existence and independence of choices come from the local conditions. -/
def change (h : Good r D) (k : Good s D) (hg : g^2 = 5)
    (a : Admissible o D) (c : Certified r o.d) (b : Certified s o.d)
    (v : covered o r) (w : covered o s) (τ : Places)
    (x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2) : F :=
  (binary h k hg a c b v w τ x y).exists.choose

local notation "f" => change h k hg a c b v w τ

theorem computes (x y : S) : Relative h h k hg τ x y (into (f x y)) :=
  (binary h k hg a c b v w τ x y).exists.choose_spec

theorem determines {x y : S} {p : F} (e : Relative h h k hg τ x y (into p)) :
    f x y = p :=
  (binary h k hg a c b v w τ x y).unique (computes h k hg a c b v w τ x y) e

theorem add_sum {x y z t : S} {p q : MS.LocalBr} (e : Profile h h k hg τ x y p)
    (j : Profile h h k hg τ z t q) : total (fun i => p i + q i) = total p + total q := by
  have m := finite_profile h h k hg τ e
  have n := finite_profile h h k hg τ j
  have u (i : Nat.Primes) :
      MS.finiteInv (fun i => p i + q i) i = MS.finiteInv p i + MS.finiteInv q i := by
    let _ : Fact i.val.Prime := ⟨i.property⟩
    exact map_add (invMap ℚ_[i.val]) _ _
  rw [total,total,total,map_add,add_add_add_comm]
  simp_rw [u]
  rw [finsum_add_distrib m n]

omit [(Xcurve r D).IsElliptic] in
theorem add_rep {x y : S} {i : Place} {z z'} (d : Delta.Rep τ x i z)
    (e : Delta.Rep τ y i z') :
    H1pi _ _ (z+z') = (Xcurve r D).torsionRes (τ i) 2 (x+y).val := by
  change H1pi _ _ z + H1pi _ _ z' = (Xcurve r D).torsionRes (τ i) 2 (x.val + y.val)
  rw [map_add,show H1pi _ _ z = _ from d,show H1pi _ _ z' = _ from e]

theorem add_left (x y z : S) : f (x+y) z = f x z + f y z := by
  obtain ⟨p,i,d⟩ := computes h k hg a c b v w τ x z
  obtain ⟨q,j,e⟩ := computes h k hg a c b v w τ y z
  apply determines
  refine ⟨_,?_,(add_sum h k hg τ i j).trans ?_⟩
  · intro l u u' m m'
    obtain ⟨x₀,s⟩ := rep_exists τ x l
    obtain ⟨y₀,t⟩ := rep_exists τ y l
    exact ((i _ _ _ s m').add_left (j _ _ _ t m')).congr
      ((add_rep τ s t).trans (Eq.symm m)) rfl
  rw [d,e,map_add]

theorem add_right (x y z : S) : f x (y+z) = f x y + f x z := by
  obtain ⟨p,i,d⟩ := computes h k hg a c b v w τ x y
  obtain ⟨q,j,e⟩ := computes h k hg a c b v w τ x z
  apply determines
  refine ⟨_,?_,(add_sum h k hg τ i j).trans ?_⟩
  · intro l u u' m m'
    obtain ⟨y₀,s⟩ := rep_exists τ y l
    obtain ⟨z₀,t⟩ := rep_exists τ z l
    exact ((i _ _ _ m s).add_right (j _ _ _ m t)
      (on_row h h hg a c c v v τ z l t) (on_row h k hg a c b v w τ z l t)).congr rfl
      ((add_rep τ s t).trans (Eq.symm m'))
  rw [d,e,map_add]

end EveryPlace
end
end CasselsRelations.Arith
