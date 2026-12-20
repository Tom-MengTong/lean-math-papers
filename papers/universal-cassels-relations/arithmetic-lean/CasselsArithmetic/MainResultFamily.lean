module

public import CasselsArithmetic.AtlasFamily
public import CasselsArithmetic.AtlasKernel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MainResult
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Atlas Module LinearMap

/-- Data fixed once for the whole progression. The final constructor
will supply the global cocycles simultaneously for every member. -/
structure ListData (o : Old P) (b : I → Row) (g : Closure) (τ : Places) where
  ref : I
  root : g^2 = 5
  cert : ∀ i, Certified (b i) o.d
  support : ∀ i, covered o (b i)
  lifts : Lifts o b τ

variable (h : ListData o b g τ)
def twist (a : Admissible o D) : Data o b D g τ :=
  packet h.cert h.support h.ref h.root τ h.lifts a

omit [Fintype I] in
theorem fixed {t : Data o b D g τ} (a : Admissible o D) (e : t.ref = h.ref) :
    t = twist h a := by
  cases t
  dsimp at e
  subst_vars
  rfl

/-- The dimension condition uses the cardinality of the actual
quotient by the rational two-torsion image. -/
def Failures (d : ℕ) (u : I → F) : Set ℕ :=
  {m | ∃ a : Admissible o m, Nat.card (Pure (twist h a)) = 2^d ∧ ¬ Rel (twist h a) u}

def Exact (d : ℕ) : Set ℕ :=
  {m | ∃ a : Admissible o m, Nat.card (Pure (twist h a)) = 2^d ∧
    ∀ u, Rel (twist h a) u ↔ u ∈ (Trace.flag o b).J₁}

theorem identify_table {n r : ℕ} {Z : (I → F) →ₗ[F] Blocks n r}
    (m : actual o b h.ref g τ n r D Z) :
    ∃ a : Admissible o D, Nat.card (Pure (twist h a)) = 2^(n+r) ∧
      ∀ u, Z u = 0 ↔ Rel (twist h a) u := by
  obtain ⟨a,t,e,A,B,k,rfl⟩ := m
  have defn := fixed h a e
  subst t
  exact ⟨a,Basis.size _ _ _ k.1, test_eq _ _ _ k.1⟩

theorem detects {d : ℕ} {u : I → F} :
    Detect (actual o b h.ref g τ) d u ⊆ Failures h d u := by
  rintro D ⟨n,r,Z,rfl,m,nz⟩
  obtain ⟨a,size,key⟩ := identify_table h m
  exact ⟨a,size,fun z => nz ((key u).mpr z)⟩

theorem exact_at {n r : ℕ} :
    ExactAt (actual o b h.ref g τ) (Trace.flag o b).J₁ n r ⊆ Exact h (n+r) := by
  rintro D ⟨Z,m,v⟩
  obtain ⟨a,size,key⟩ := identify_table h m
  refine ⟨a,size,fun u => ?_⟩
  rw [← v,mem_ker,key]

end MainResult
end
end CasselsRelations.Arith
