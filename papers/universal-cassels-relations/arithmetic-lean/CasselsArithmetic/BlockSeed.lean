module

public import CasselsArithmetic.BlockTranslate
public import CasselsArithmetic.BlockRows

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open LinearMap
variable {I U J : Type} [Fintype I] [AddCommGroup U] [Module F U]
    {o : Old I} {A : Flag U} {B : Rows A I} {τ : Places}
    {T : Family U} (idx : Indexing o B J)

def firstBlock {n r : ℕ} (S : U →ₗ[F] Blocks n r) :=
  (fst F (Upper n) (Rectangle n r × Upper r)).comp S

/-- One seed per prepared frame suffices for the even K × K calculation.
There is no need to verify that calculation on the infinitely many
new twists, or to fit the J data on all aligned frames. -/
def SeedInput (idx : Indexing o B J) (τ : Places) (T : Family U) : Prop :=
  ∀ {n r} (a : Vec r →ₗ[F] Vec n) (L : Tail n I) (G : Alt n),
    Prepared a L G → ∃ (s : Seed o (request o L)) (R : U →ₗ[F] Upper n),
      ReadTable idx τ L s.q s.D R ∧
      (∀ u : ker B.parity, EvenRead o L s.q (B.m u) (R u.val)) ∧
      ∀ D, (∃ Z, D = s.extend Z ∧ Batch s.N 0 Z) → Plane.Common o L s.q D τ G →
        ∃ S, T n r D S ∧ ReadTable idx τ L s.q D (firstBlock S) ∧ JRead o L s.q a B S

theorem seed_supply (e : SeedInput idx τ T) : ArithmeticInput B (Frame.bits o) (inClass o T) := by
  intro n r _ _ a L G ready base
  obtain ⟨s,R,t,even,jread⟩ := e a L G ready
  obtain ⟨M,m⟩ := Signed.initial (idx.c idx.ref) (idx.w idx.ref) (aligned s) τ
  obtain ⟨K,k⟩ := entry_surjective n base
  apply (Signed.translate s τ G (M+K)).mono
  rintro D ⟨adm,al,common,step,shift⟩
  obtain ⟨S,b,z,h⟩ := jread D step common
  have tr := shift _ (idx.c idx.ref) (idx.w idx.ref) M m
  have eq : M+(M+K) = K := by
    rw [← add_assoc,show M + M = 0 by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact twice (M.val x y),zero_add]
  rw [eq] at tr
  have hr := z idx.ref
  rw [idx.first] at hr
  have f : (S B.ref).1 = base :=
    ((reference (idx.c idx.ref) (idx.w idx.ref) al tr _).mp hr).trans k
  have E : LocalRead o L s.q a B S := by
    refine ⟨fun u => ?_,h⟩
    change EvenRead o L s.q (B.m u) (firstBlock S u.val)
    rw [even_unchanged idx s t z step u]
    exact even u
  have p (u : ker B.parity) := KK al (E.1 u)
  have g := KH E
  have l := HH al E
  rw [read_KK s] at p
  rw [read_KH s] at g
  rw [read_HH s] at l
  exact ⟨S,⟨adm,b⟩,f,p,g,l⟩

theorem from_seed (e : SeedInput idx τ T) : Realization A (inClass o T) :=
  realization B (Frame.bits o) (seed_supply idx e)

end Blocks42
end
end CasselsRelations.Arith
