import PAInterval

/-! Only one reduced residue can fail at each small prime square.
Pick an actual bad prime if there is one, so no CRT solution needs
to be found when the class is empty. -/
open Finset Real
namespace FourSelmer.PrimeSample
noncomputable section
variable {M : ℕ} {x A : ℝ} {a : ZMod M} {l k : ℤ} {q p : ℕ}

structure Slice (a : ZMod M) (x A : ℝ) (l k : ℤ) : Prop where
  unit : IsUnit a
  two : 2 ∣ M
  slope : l ≠ 0
  supp : ∀ q : ℕ, q.Prime → q ∣ l.natAbs → q ∣ M
  pos : ∀ p ∈ cell a x, 0 < l*(p:ℤ)+k
  top : ∀ p ∈ cell a x, (affineValue l k p:ℝ) ≤ A*x
  cop : ∀ p ∈ cell a x, M.Coprime (affineValue l k p)

def loss (a : ZMod M) (x : ℝ) (l k : ℤ) (q : ℕ) : Finset ℕ :=
  (cell a x).filter fun p => q*q ∣ affineValue l k p

lemma Slice.cancel (S : Slice a x A l k) (hq : q.Prime) (hf : M.Coprime q) :
    IsUnit (l : ZMod (q*q)) := by
  have h : q.Coprime l.natAbs :=
    hq.coprime_iff_not_dvd.mpr fun d => (hq.coprime_iff_not_dvd.mp hf.symm) (S.supp q hq d)
  have u := (ZMod.isUnit_iff_coprime l.natAbs (q*q)).mpr (h.symm.mul_right h.symm)
  rcases Int.natAbs_eq l with t | t
  · rw [t,Int.cast_natCast]
    exact u
  rw [t,Int.cast_neg,Int.cast_natCast]
  exact u.neg

lemma Slice.zero (S : Slice a x A l k) (e : p ∈ loss a x l k q) :
    (l : ZMod (q*q))*p+k = 0 := by
  obtain ⟨hp,hd⟩ := mem_filter.mp e
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have g : (affineValue l k p : ℤ) = l*(p:ℤ)+k := Int.toNat_of_nonneg (S.pos p hp).le
  rw [←Int.cast_natCast, g, Int.cast_add, Int.cast_mul, Int.cast_natCast] at z
  exact z


lemma Slice.capture (S : Slice a x A l k)
    (hq : q.Prime) (hf : M.Coprime q) (hx : (q:ℝ) ≤ x/2)
    (hp : p ∈ loss a x l k q) :
    IsUnit (p : ZMod (M*(q*q))) ∧ loss a x l k q ⊆ cell (p : ZMod (M*(q*q))) x := by
  obtain ⟨pr,h1,_,h3⟩ := (in_cell _ _ _).mp (mem_filter.mp hp).1
  have c : p.Coprime M := (ZMod.isUnit_iff_coprime _ _).mp (h3.symm ▸ S.unit)
  have d := pr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq.pos (Nat.cast_lt.mp (hx.trans_lt h1)))
  refine ⟨(ZMod.isUnit_iff_coprime _ _).mpr (c.mul_right (d.mul_right d)),?_⟩
  intro r hr
  obtain ⟨pr',u,v,w⟩ := (in_cell _ _ _).mp (mem_filter.mp hr).1
  refine (in_cell _ _ _).mpr ⟨pr',u,v,?_⟩
  apply (ZMod.chineseRemainder (hf.mul_right hf)).injective
  rw [map_natCast,map_natCast]
  apply Prod.ext
  · exact w.trans h3.symm
  exact (S.cancel hq hf).mul_left_cancel
    (add_right_cancel ((S.zero hr).trans (S.zero hp).symm))


variable [NeZero M]

lemma Slice.small (S : Slice a x A l k) (hx : 0 ≤ x)
    (hq : q.Prime) (hf : M.Coprime q) (h : (q:ℝ) ≤ x/2) :
    ((loss a x l k q).card:ℝ) ≤
      ((cell a x).card + dev x M)/(q*(q-1:ℝ)) + dev x (M*(q*q)) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rcases (loss a x l k q).eq_empty_or_nonempty with e|⟨p,hp⟩
  · rw [e,card_empty,Nat.cast_zero]
    have hm := dev_nonneg x (NeZero.pos M)
    have hn := dev_nonneg x (NeZero.pos (M*(q*q)))
    have hi : (1:ℝ) < q := by exact_mod_cast hq.one_lt
    positivity
  obtain ⟨u,r⟩ := S.capture hq hf h hp
  exact (Nat.cast_le.mpr (card_le_card r)).trans (refine_cost hx a S.unit hq hf _ u)

#print axioms Slice.small
end
end FourSelmer.PrimeSample
