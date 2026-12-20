module

public import CasselsRelations.Certificates

@[expose] public section

/-! The paper uses the least positive compatible local residue. We check
minimality for every constraint separately, which also proves the joint
minimality at a prime shared by several constraints. -/
namespace CasselsRelations

def before (c : ℤ) (d p : ℕ) : Bool :=
  0 < d%p && (List.range (d%p)).all fun j =>
    j == 0 || (((c*j % (p:ℤ)).toNat ^ (p/2)) % p == 1)

def Least (c : ℤ) (d p : ℕ) : Prop :=
  0 < d%p ∧ ¬ IsSquare ((c : ZMod p) * ((d%p : ℕ) : ZMod p)) ∧
  ∀ j : ℕ, 0 < j → ¬ IsSquare ((c : ZMod p) * j) → d%p ≤ j

theorem before_spec {c : ℤ} {d p : ℕ} (pr : p.Prime)
    (h : ¬ IsSquare ((c*d : ℤ) : ZMod p)) (b : before c d p) : Least c d p := by
  let _ : Fact p.Prime := ⟨pr⟩
  let _ : Fact (1 < p) := ⟨pr.one_lt⟩
  simp only [before,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,beq_iff_eq] at b
  refine ⟨b.1,?_,?_⟩
  · simpa [ZMod.natCast_mod] using h
  intro j pos ns
  by_contra! lt
  have pow := (b.2 j lt).resolve_left (Nat.ne_of_gt pos)
  have a : (c*j % (p:ℤ)).toNat = ((c : ZMod p) * j).val := by
    rw [← ZMod.val_intCast (n := p), Int.cast_mul,Int.cast_natCast, Int.toNat_natCast]
  rw [a,← ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_zmod_val] at pow
  have ne : (c : ZMod p) * j ≠ 0 := fun e => ns (e.symm ▸ IsSquare.zero)
  apply ns
  apply (ZMod.euler_criterion p ne).mpr
  exact ZMod.val_injective p (pow.trans (ZMod.val_one (n := p)).symm)

def priorRows (rs : List Row) (d : ℕ) : Bool :=
  rs.all fun r => r.nf.all (before (-2*r.a) d) && r.wf.all (before r.a d)

def MinimalResidues (rs : List Row) (d : ℕ) : Prop :=
  ∀ r ∈ rs, (∀ p : ℕ, p.Prime → p ∣ r.N.natAbs → Least (-2*r.a) d p) ∧
    (∀ p : ℕ, p.Prime → p ∣ r.W.natAbs → Least r.a d p)

theorem minimal {rs : List Row} {d : ℕ} (c : Certificate rs d) (b : priorRows rs d) :
    MinimalResidues rs d := by
  intro r hr
  have a := c.parameters r hr
  have test := List.all_eq_true.mp b r hr
  rw [Bool.and_eq_true] at test
  constructor
  · intro p pr dvd
    exact before_spec pr (a.atN p pr dvd).2 (List.all_eq_true.mp test.1 p
      (a.n_fac.mem_iff.mpr ((Nat.mem_primeFactorsList_iff_dvd a.n_ne pr).mpr dvd)))
  · intro p pr dvd
    exact before_spec pr (a.atW p pr dvd).2 (List.all_eq_true.mp test.2 p
      (a.w_fac.mem_iff.mpr ((Nat.mem_primeFactorsList_iff_dvd a.w_ne pr).mpr dvd)))

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem L42.minimal : MinimalResidues L42.rows L42.residue :=
  CasselsRelations.minimal L42.certificate (by decide +kernel)

theorem L76.minimal : MinimalResidues L76.rows L76.residue :=
  CasselsRelations.minimal L76.certificate (by decide +kernel)

end CasselsRelations
