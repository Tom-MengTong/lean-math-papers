import TwistOverlap
import BinomLaw
open Finset
noncomputable section
namespace FourSelmer.Signs

def countAt (l k : ℤ) (n q : ℕ) :=
  if h : q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    ones (read (l:ZMod q) (k:ZMod q) (n:ZMod q))
  else 0

def scoreAt (l k : ℤ) (d n : ℕ) := ∑ q ∈ d.primeFactors, countAt l k n q

variable {Z : ℕ} {Q P : Finset ℕ} {L : ℝ} {l k : ℤ}

theorem chain_prod (hq : Pool Z Q) (hp : P ⊆ Q)
    (ha : ∀ q ∈ Q, (l:ZMod q) ≠ 0 ∧ (k:ZMod q) ≠ 0 ∧ L ≤ q) :
    ∃ z, Chain L (modulus P) P.card z ∧
      ∀ n : ℕ, z n = ∑ q ∈ P, countAt l k n q := by
  induction P using Finset.induction_on with
  | empty => exact ⟨_,by simpa [modulus] using (Chain.nil (Q:=L)),by simp⟩
  | @insert q P hn ih =>
    have hs : P ⊆ Q := (subset_insert _ _).trans hp
    have hmem := hp (mem_insert_self q P)
    obtain ⟨hpr,ho,_⟩ := hq q hmem
    obtain ⟨hl,hk,hL⟩ := ha q hmem
    let _ : Fact q.Prime := ⟨hpr⟩
    have hc : q.Coprime (modulus P) := by
      apply hpr.coprime_iff_not_dvd.mpr
      intro h
      have hv : q ∈ (modulus P).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr,h,(hq.restrict hs).pos.ne'⟩
      rw [modulus,Nat.primeFactors_prod (fun p a => (hq p (hs a)).1)] at hv
      exact hn hv
    obtain ⟨z,hz,hval⟩ := ih hs
    rw [show modulus (insert q P) = q*modulus P by simp [modulus,hn],card_insert_of_notMem hn]
    refine ⟨_,Chain.cons hc (by omega) hl hk hL hz,?_⟩
    intro n
    rw [sum_insert hn,extend,map_natCast]
    simp [countAt,hpr,add_comm,hval]
#print axioms chain_prod
end FourSelmer.Signs
