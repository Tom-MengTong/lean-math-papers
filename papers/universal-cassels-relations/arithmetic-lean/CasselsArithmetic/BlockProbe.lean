module

public import CasselsRelations.Restrictions

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open Finset
variable {I : Type} [Fintype I] {o : Old I} {n D : ℕ} {L : Tail n I}
    {q : Site n I → ℕ}

/-- A separate test twist for one specified split coordinate.
Both roots yield the zero diagonal. -/
structure Probe (o : Old I) (p l : ℕ) : Prop where
  prime : p.Prime
  split : nb p 5 = 0
  extra : l.Prime
  inert : nb l 5 = 1
  admissible : Admissible o (p*l)
  zero : ∀ g, Root p g → nb p (diag (p*l) p g) = 0

theorem probe (a : Aligned o L q D) (i : Site n I) (bound : ℕ) :
    ∃ l > bound, Probe o (q i) l := by
  let p := q i
  have pr : p.Prime := a.system.prime i (mem_univ _)
  have odd : 2 < p := a.system.odd i (mem_univ _)
  have co : p.Coprime o.M := a.system.cop i (mem_univ _)
  have sp : nb p 5 = 0 := ((a.split p pr).mpr ⟨i,rfl⟩).2
  have gt : 5 < p := by
    have hd : ¬ p ∣ 5 := fun h => pr.coprime_iff_not_dvd.mp co (dvd_trans h o.five)
    have hp : p ≠ 5 := fun e => hd (by rw [e])
    have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr)
    have h3 : p ≠ 3 := by
      intro he
      have r : Root p (a.roots i).choose := (a.roots i).choose_spec
      unfold Root at r
      rw [he] at r
      exact (by decide : ∀ z : ZMod 3, z^2 ≠ 5) _ r
    omega
  obtain ⟨g,hg⟩ := a.roots i
  have sys : System o.M univ (fun _ : Unit => p) :=
    ⟨fun _ _ => pr,fun _ _ => odd,fun _ _ => co,fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨z,hz,h⟩ := inverse o.pos.ne' co
  obtain ⟨l,hl,pl,el,bl⟩ := prime_bits sys o.pos.ne' (hz.mul_left o.unit)
    (fun _ => nb p (10+2*g)) (max bound p)
  have lt := (le_max_right _ _).trans_lt hl
  have cl : p*l ≡ o.d [MOD o.M] := by
    apply (el.mul_left p).trans
    rw [← mul_assoc]
    exact (h.mul_right _).trans (by rw [one_mul])
  have e3 := (cl.of_dvd o.five).trans (o.class40.of_dvd (show 5 ∣ 40 by decide))
  have h5 : nb 5 (p*l) = 1 := (nb_congr e3).trans (nb_one.mpr (by decide))
  have p5 := (Nat.coprime_primes (by decide : Nat.Prime 5) pr).mpr gt.ne
  have l5 := (Nat.coprime_primes (by decide : Nat.Prime 5) pl).mpr (gt.trans lt).ne
  rw [nb_mul (by decide : Nat.Prime 5) p5 l5,← five p pr gt,sp,zero_add,
    ← five l pl (gt.trans lt)] at h5
  have cop := (Nat.coprime_primes pr pl).mpr lt.ne
  refine ⟨l,(le_max_left _ _).trans_lt hl,pr,sp,pl,h5,
    ⟨Nat.mul_pos pr.pos pl.pos,(Nat.squarefree_mul cop).mpr
      ⟨pr.prime.squarefree,pl.prime.squarefree⟩,cl⟩,?_⟩
  intro f hf
  change nb p (diag (p*l) p f) = 0
  rw [Primes.diag,Nat.mul_div_cancel_left _ pr.pos,nb_mul pr cop (factor_unit pr gt hf),
    factor_bit pr gt hf hg,show nb p l = _ from bl () (mem_univ _),twice]

end Blocks42
end
end CasselsRelations.Arith
