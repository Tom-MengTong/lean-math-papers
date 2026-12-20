module

public import CasselsRelations.Checks
public import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

/-! Soundness of the congruence and support checks. -/
namespace CasselsRelations

theorem smallPrime_spec {p : ℕ} (h : smallPrime p) : 5 < p ∧ p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hp,hb⟩,ht⟩ := h
  refine ⟨hp, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩⟩
  intro m hm hs hd
  have h₁ := Nat.sqrt_lt.mpr hb
  have h₂ := Nat.sqrt_lt_self (n := p) (by omega)
  have := ht m (by omega)
  have := Nat.mod_eq_zero_of_dvd hd
  omega

theorem euler_spec {p : ℕ} {t : ℤ} (hp : 5 < p) (pr : p.Prime) (h : euler t p) :
    ¬IsSquare (t : ZMod p) := by
  let _ : Fact p.Prime := ⟨pr⟩
  let _ : Fact (1 < p) := ⟨by omega⟩
  have a : (t % (p:ℤ)).toNat = (t : ZMod p).val := by
    rw [← ZMod.val_intCast (n := p), Int.toNat_natCast]
  simp only [euler, beq_iff_eq, a] at h
  have b : ((t : ZMod p) ^ (p/2)).val = p-1 := by
    rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val] at h
    exact h
  have ne : (t : ZMod p) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : p/2 ≠ 0), ZMod.val_zero] at b
    omega
  intro sq
  rw [(ZMod.euler_criterion p ne).mp sq, ZMod.val_one] at b
  omega

structure Certified (r : Row) (d : ℕ) : Prop where
  primitive : Nat.Coprime r.x.natAbs r.y.natAbs
  unit10 : Nat.Coprime r.x.natAbs 10
  evenY : r.y % 2 = 0
  n_ne : r.N.natAbs ≠ 0
  w_ne : r.W.natAbs ≠ 0
  n_fac : r.nf.Perm r.N.natAbs.primeFactorsList
  w_fac : r.wf.Perm r.W.natAbs.primeFactorsList
  atN : ∀ p : ℕ, p.Prime → p ∣ r.N.natAbs → 5 < p ∧ ¬IsSquare ((-2*r.a*d : ℤ) : ZMod p)
  atW : ∀ p : ℕ, p.Prime → p ∣ r.W.natAbs → 5 < p ∧ ¬IsSquare ((r.a*d : ℤ) : ZMod p)

private theorem factor_spec {l : List ℕ} {n : ℕ} {t : ℤ} (ha : n = l.prod)
    (hb : l.all (fun p => smallPrime p && euler t p)) :
    n ≠ 0 ∧ l.Perm n.primeFactorsList ∧
    ∀ p : ℕ, p.Prime → p ∣ n → 5 < p ∧ ¬IsSquare (t : ZMod p) := by
  simp only [List.all_eq_true, Bool.and_eq_true] at hb
  have hp : ∀ p ∈ l, Nat.Prime p := fun p h => (smallPrime_spec (hb p h).1).2
  have hn : n ≠ 0 := ha.symm ▸ List.prod_ne_zero fun h => (hp 0 h).ne_zero rfl
  have perm := Nat.primeFactorsList_unique ha.symm hp
  refine ⟨hn, perm, ?_⟩
  intro p prime dvd
  have hs := hb p (perm.mem_iff.mpr ((Nat.mem_primeFactorsList_iff_dvd hn prime).mpr dvd))
  have h := (smallPrime_spec hs.1).1
  exact ⟨h, euler_spec h prime hs.2⟩

theorem Row.certified {r : Row} {d : ℕ} (h : r.valid d) : Certified r d := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hx,hu⟩,hy⟩,hn⟩,hw⟩,ln⟩,lw⟩ := h
  obtain ⟨n,fn',an⟩ := factor_spec hn ln
  obtain ⟨w,fw,aw⟩ := factor_spec hw lw
  exact ⟨hx,hu,hy,n,w,fn',fw,an,aw⟩

theorem mask_spec (l : List ℕ) (p : ℕ) : (mask l).testBit p = true ↔ p ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    change (2^a ||| mask l).testBit p = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    rw [Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := a)]

def Row.bad (r : Row) : Set ℕ := {p | p.Prime ∧ p ∣ r.N.natAbs * r.W.natAbs}

theorem Certified.support_iff {r : Row} {d : ℕ} (c : Certified r d) (p : ℕ) :
    r.support.testBit p = true ↔ p ∈ r.bad := by
  rw [Row.support, mask_spec, List.mem_append, c.n_fac.mem_iff, c.w_fac.mem_iff]
  by_cases h : p.Prime
  · simp [Row.bad, h, h.dvd_mul, Nat.mem_primeFactorsList_iff_dvd c.n_ne h,
      Nat.mem_primeFactorsList_iff_dvd c.w_ne h]
  · simp [Row.bad, h, show p ∉ r.N.natAbs.primeFactorsList from
      fun hp => h (Nat.prime_of_mem_primeFactorsList hp),
      show p ∉ r.W.natAbs.primeFactorsList from fun hp => h (Nat.prime_of_mem_primeFactorsList hp)]

theorem distinct_support {rs : List Row} {d : ℕ} (h : ∀ r ∈ rs, Certified r d)
    (nodup : (rs.map Row.support).Nodup) :
    (rs.map Row.bad).Nodup := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map] at nodup ⊢
    refine ⟨?_,ih (fun a ha => h a (by simp [ha])) nodup.2⟩
    rintro ⟨a,ha,eq⟩
    apply nodup.1
    refine ⟨a,ha,Nat.eq_of_testBit_eq ?_⟩
    intro p
    apply Bool.eq_iff_iff.mpr
    rw [(h a (by simp [ha])).support_iff, (h r (by simp)).support_iff,eq]

end CasselsRelations
