module

public import CasselsArithmetic.DomainEntries
public import CasselsArithmetic.StatementEach

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Domain
open Primes CasselsRelations.Frame Atlas MainResult Module LinearMap
variable {I : Type} [Fintype I] {x y : I → ℤ} {d : ℕ}
    (h : Paper.Input x y d) (j : I)
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
local notation "O" => Paper.old h
local notation "A₀" => Trace.flag (Paper.old h) (Paper.rows x y)
local notation "L" => Paper.setup h j
local notation "U" => I → F

open Statement
/-- Detection can already be made in dimension two for the first two
universal block tests. -/
theorem not_first {u : U} (v : u ∉ (A₀).J) :
    Set.Infinite {m | ∃ a : Admissible O m, finrank F (V (twist L a)) = 2 ∧
      ¬ ZeroKK (twist L a) u} := by
  let z : Slot 2 := ⟨1,⟨0,by decide⟩⟩
  obtain ⟨p,hp,n⟩ := distinguish (A₀).J v z
  apply (MainResult.blocks L 2 0 (by decide) (by decide) p 0 0 hp (by simp) (by simp)).mono
  rintro D ⟨Z,⟨a,t,e,A,B,k,rfl⟩,x,_,_⟩
  have g := MainResult.fixed L a e
  subst t
  refine ⟨a,(size _ _).mp (Basis.size _ _ _ k.1),fun f => n ?_⟩
  exact (x u).symm.trans ((entries _ A B k u).1 f)

theorem not_second {u : U} (p : u ∈ (A₀).J) (v : u ∉ (A₀).J₀) :
    Set.Infinite {m | ∃ a : Admissible O m, finrank F (V (twist L a)) = 2 ∧
      ¬ ZeroKV (twist L a) u} := by
  obtain ⟨m,hm,n⟩ := distinguish (A₀).J₀ v ((0,0) : Fin 1 × Fin 1)
  apply (MainResult.blocks L 1 1 le_rfl (by decide) 0 m 0 (by simp) hm (by simp)).mono
  rintro D ⟨Z,⟨a,t,e,A,B,k,rfl⟩,_,x,_⟩
  have g := MainResult.fixed L a e
  subst t
  refine ⟨a,(size _ _).mp (Basis.size _ _ _ k.1),fun f => n ?_⟩
  exact (x u p).symm.trans ((entries _ A B k u).2 f)

end Domain
end
end CasselsRelations.Arith
