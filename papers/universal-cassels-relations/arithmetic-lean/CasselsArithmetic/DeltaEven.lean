module

public import CasselsArithmetic.DeltaAnchor

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
open Primes CasselsRelations.Frame
variable {r s t : Row} {D : ℕ} {g : Closure}
  [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic] [(Xcurve t D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {q : Site n I → ℕ}
  (h : Good r D) (k : Good s D) (l : Good t D) (hg : g^2 = 5)
  (al : Aligned o L q D) (cr : Certified r o.d) (cs : Certified s o.d) (ct : Certified t o.d)
  (wr : covered o r) (ws : covered o s) (wt : covered o t) (τ : Places)
local notation "X" => Xcurve r D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2

variable {x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2}

theorem relative_two {a : AddCircle (1:ℚ)} (p : Relative h k l hg τ x y a) :
    (2:ℕ) • a = 0 := by
  obtain ⟨c,e,rfl⟩ := p
  have kill (v : Place) : (2:ℕ) • c v = 0 := by
    obtain ⟨z,i⟩ := rep_exists τ x v
    obtain ⟨w,j⟩ := rep_exists τ y v
    exact (e v z w i j).two
  have f (p : Nat.Primes) : (2:ℕ) • MS.finiteInv c p = 0 := by
    let _ : Fact p.val.Prime := ⟨p.property⟩
    change (2:ℕ) • invMap ℚ_[p.val] (c (finitePlace p.val)) = 0
    erw [← map_nsmul,kill,map_zero]
  have u := finite_profile h k l hg τ e
  have i : (2:ℕ) • (∑ᶠ p, MS.finiteInv c p) = 0 := by
    rw [two_smul,← finsum_add_distrib u u]
    simp_rw [← two_smul ℕ,f]
    simp
  rw [total,smul_add,i,← map_nsmul,kill,map_zero,add_zero]

theorem even_sum {J : Type} [Fintype J] (ev : Even (Fintype.card J))
    {a : AddCircle (1:ℚ)} (b : J → AddCircle (1:ℚ))
    (i : (2:ℕ) • a = 0) (j : ∀ t, (2:ℕ) • (a - b t) = 0) :
    ∑ t, b t = ∑ t, (a - b t) := by
  have key (t) : b t = a + (a - b t) := by
    have z : -(a - b t) = a - b t := neg_eq_of_add_eq_zero_left (by rw [← two_smul ℕ,j])
    calc
      _ = a + -(a - b t) := by abel
      _ = _ := by rw [z]
  conv_lhs => arg 2; ext t; rw [key t]
  obtain ⟨m,hm⟩ := ev
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hm,← two_mul,
    mul_comm,mul_smul,i,smul_zero,zero_add]

end Delta
end
end CasselsRelations.Arith
