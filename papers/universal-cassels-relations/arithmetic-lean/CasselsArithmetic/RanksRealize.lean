module

public import CasselsArithmetic.RanksBounds
public import CasselsArithmetic.RankResultSharp
public import CasselsArithmetic.StatementSimultaneous

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace Ranks
open Module LinearMap Classical Primes CasselsRelations.Frame
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

open Atlas MainResult Statement
variable {I : Type} [Fintype I] {x y : I → ℤ} {d : ℕ}
    (h : Paper.Input x y d) (j : I)
local notation "O" => Paper.old h
local notation "A₀" => Trace.flag (Paper.old h) (Paper.rows x y)
local notation "L" => Paper.setup h j
local notation "U" => I → F

theorem from_blocks {n r k : ℕ} {u : U}
    (e : (RankResult.ranks h j n r u k).Infinite) :
    (atRank h j u (n+r) k).Infinite := by
  apply e.mono
  rintro m ⟨a,f,_,w⟩
  refine ⟨a,?_,w⟩
  rw [← f.finrank_eq,finrank_prod]
  simp [Vec]

theorem from_first {s k : ℕ} (u : U) (es : Even s)
    (C : (U ⧸ (A₀).J) →ₗ[F] Alt s) (w : finrank F (range (C ((A₀).J.mkQ u)).val) = k) :
    (atRank h j u s k).Infinite := by
  apply (Statement.all_forms h j es C).mono
  rintro m ⟨a,f,c⟩
  refine ⟨a,?_,(transport f _ _ (c u)).trans w⟩
  rw [← f.finrank_eq]
  simp [Vec]

/-- Every allowed rank is attained infinitely often in the specified
dimension. One chooses the isogeny dimensions after fixing the rank. -/
theorem sufficient {u : U} {s k : ℕ} (e : permitted x y u s k) :
    (atRank h j u s k).Infinite := by
  obtain ⟨es,ek,le,half,zero⟩ := e
  by_cases z : k = 0
  · subst k
    apply from_first h j u es 0
    change finrank F (range (0 : Vec s →ₗ[F] Dual F (Vec s))) = 0
    simp
  by_cases w : u ∈ (A₀).J
  · obtain ⟨a,rfl⟩ := es
    by_cases b : u ∈ (A₀).J₀
    · have n : u ∉ (A₀).J₁ := fun c => z (zero ((Statement.tests h u).2.2.mp c))
      have t := half ((Statement.tests h u).2.1.mp b)
      exact from_blocks h j (RankResult.quotient_sharp h j le_rfl
        (by simp : Even (a-a)) b n (by omega) ek)
    obtain ⟨r,rfl⟩ := ek
    have ea : Even (a+a-r-r) := ⟨a-r,by omega⟩
    have many := from_blocks h j (RankResult.cross_sharp h j (by omega) ea w b)
    rwa [show a+a-r+r = a+a by omega,two_mul] at many
  obtain ⟨P,dP⟩ := RankResult.prescribed le ek
  obtain ⟨C,hC⟩ := RankResult.insert (A₀).J w P
  change C ((A₀).J.mkQ u) = P at hC
  exact from_first h j u es C (by rw [hC,dP])

/-- Corollary 4.3. At fixed pure dimension and for one coefficient
vector, the elementary conditions are necessary. Whenever they hold
there are infinitely many witnesses in this same residue class. -/
theorem classification (u : U) (s k : ℕ) :
    ((atRank h j u s k).Nonempty ↔ permitted x y u s k) ∧
    ((atRank h j u s k).Infinite ↔ permitted x y u s k) :=
  ⟨⟨necessary h j,fun p => (sufficient h j p).nonempty⟩,
   ⟨fun p => necessary h j p.nonempty,sufficient h j⟩⟩

end Ranks
end
end CasselsRelations.Arith
