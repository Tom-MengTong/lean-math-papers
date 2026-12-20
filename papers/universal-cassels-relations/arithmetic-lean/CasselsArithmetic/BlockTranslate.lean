module

public import CasselsArithmetic.BlockReference
public import CasselsArithmetic.ScaleOrbit

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open LinearMap
variable {I U J : Type} [Fintype I] [AddCommGroup U] [Module F U]
    {o : Old I} {n : ℕ} {L : Tail n I} {A : Flag U}
    {B : Rows A I} {τ : Places}

/-- Label the basis by eligible curves and select the actual reference. -/
structure Indexing (o : Old I) (B : Rows A I) (J : Type) where
  g : Module.Basis J F U
  row : J → Row
  c : ∀ j, Certified (row j) o.d
  w : ∀ j, covered o (row j)
  odd : ∀ j, B.parity (g j) = 1
  ref : J
  first : g ref = B.ref

variable (idx : Indexing o B J) (s : Seed o (request o L))

def ReadTable (idx : Indexing o B J) (τ : Places) (L : Tail n I)
    (q : Site n I → ℕ) (D : ℕ) (R : U →ₗ[F] Upper n) : Prop :=
  ∀ j, Reads (idx.row j) D τ L q (R (idx.g j))

theorem read_table (τ : Places) :
    ∃! R, ReadTable idx τ L s.q s.D R := by
  obtain ⟨M,hM,_⟩ := (Signed.seed_values s τ idx.row idx.c idx.w)
  let R := idx.g.constr F (fun j => entry n (M j))
  have test (j) := reference (idx.c j) (idx.w j) (aligned s) (hM j)
  refine ⟨R,fun j => (test j _).mpr ?_,fun P t => idx.g.ext fun j => ?_⟩
  · simp [R]
  · rw [(test j _).mp (t j)]
    simp [R]

/-- All even combinations of ordinary reference restrictions are
unchanged on the entire inert batch orbit. -/
theorem table_change {R R' : U →ₗ[F] Upper n} {D : ℕ}
    (p : ReadTable idx τ L s.q s.D R) (q : ReadTable idx τ L s.q D R')
    (step : ∃ T, D = s.extend T ∧ Batch s.N 0 T) :
    ∃ C : Upper n, ∀ u, R' u = R u + B.parity u • C := by
  obtain ⟨T,rfl,b⟩ := step
  obtain ⟨M,hM,_⟩ := Signed.seed_values s τ idx.row idx.c idx.w
  have pick (j) := (Signed.initial (idx.c j) (idx.w j) (stable s b) τ)
  choose N hN using pick
  have fix := b.old_places (dvd_trans (by decide : 8 ∣ 40) s.forty)
  let C := entry n (M idx.ref + N idx.ref)
  have eq : R' = R + B.parity.smulRight C := by
    apply idx.g.ext
    intro j
    rw [LinearMap.add_apply,smulRight_apply,idx.odd,one_smul,
      (reference (idx.c j) (idx.w j) (aligned s) (hM j) _).mp (p j),
      (reference (idx.c j) (idx.w j) (stable s b) (hN j) _).mp (q j)]
    have inc : M idx.ref + N idx.ref = M j + N j := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      have e (i : J) := Signed.signed_change (idx.c i) (idx.w i) τ (aligned s)
        (hM i) T b fix (stable s b) _ (hN i) x y
      change (M idx.ref).val x y + (N idx.ref).val x y = (M j).val x y + (N j).val x y
      rw [← e j,← e idx.ref,← add_assoc,← add_assoc,twice,twice]
    unfold C
    rw [inc,map_add,← add_assoc,show entry n (M j) + entry n (M j) = 0 from funext fun _ => twice _,zero_add]
  exact ⟨C,fun u => by rw [eq,LinearMap.add_apply,smulRight_apply]⟩

theorem even_unchanged {R R' : U →ₗ[F] Upper n} {D : ℕ}
    (p : ReadTable idx τ L s.q s.D R) (q : ReadTable idx τ L s.q D R')
    (step : ∃ T, D = s.extend T ∧ Batch s.N 0 T) (u : ker B.parity) :
    R' u.val = R u.val := by
  obtain ⟨C,h⟩ := table_change idx s p q step
  rw [h,mem_ker.mp u.property,zero_smul,add_zero]

end Blocks42
end
end CasselsRelations.Arith
