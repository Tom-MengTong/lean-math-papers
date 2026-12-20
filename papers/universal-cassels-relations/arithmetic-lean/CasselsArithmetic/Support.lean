module

public import CasselsArithmetic.Spaces
public import CasselsArithmetic.Dyadic

@[expose] public section
/-! The archimedean sign, dyadic condition, square at 5 and
absence of valuations off the split support. Representatives here
have been divided by the incoming class of 5 if necessary. -/
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Finset Classical
noncomputable section

theorem prime_mod_four {p : ℕ} (pr : p.Prime) (gt : 2 < p) :
    (p : ZMod 4) = (sign (eps p) : ZMod 4) := by
  have odd := pr.eq_two_or_odd.resolve_left (by omega)
  have e : (p : ZMod 4) = ↑(p%4) := by rw [ZMod.natCast_mod]
  rw [e]
  unfold eps
  by_cases eq : p%4 = 3
  · rw [eq]; decide
  · rw [show p%4 = 1 by omega]; decide

theorem sign_cases (a : F) : (sign a : ZMod 4) = 1 ∨ (sign a : ZMod 4) = -1 := by
  rcases binary a with rfl|rfl <;> decide

variable {J : Type} [Fintype J] {D : ℕ} {q g : J → ℕ}
scoped instance fact_five : Fact (Nat.Prime 5) := ⟨by decide⟩
namespace SplitData
variable (s : SplitData D q g) (w : J → F)
include s

theorem magnitude : 0 < mag q 0 w := by
  simp only [mag,ite_true,one_mul]
  exact prod_pos (fun i _ => by split; exact Nat.one_pos; exact (s.pr i).pos)

theorem infinity (a : F) : 0 < (scalar q a 0 w : ℝ) ↔ a = 0 := by
  have m : 0 < (mag q 0 w : ℝ) := by exact_mod_cast s.magnitude w
  rcases binary a with rfl|rfl <;> simp [scalar,sign,m,m.le]

theorem off_support (a : F) {p : ℕ} [Fact p.Prime] (h : ∀ i, p ≠ q i) :
    IsUnit (scalar q a 0 w : ℤ_[p]) := by
  have pr := (Fact.out : p.Prime)
  have c : p.Coprime (mag q 0 w) := by
    simp only [mag,ite_true,one_mul]
    apply Nat.Coprime.prod_right
    intro i _
    split
    · exact Nat.coprime_one_right _
    · exact (Nat.coprime_primes pr (s.pr i)).mpr (h i)
  rw [PadicInt.isUnit_iff]
  apply le_antisymm (PadicInt.norm_le_one _) (not_lt.mp _)
  rw [small_iff,scalar,map_intCast,Int.cast_mul,Int.cast_natCast]
  exact mul_ne_zero (by unfold sign; split <;> simp) (nz pr c)

theorem at_five (a : F) : IsSquare (scalar q a 0 w : ℚ_[5]) := by
  have co (i) : Nat.Coprime 5 (q i) :=
    (Nat.coprime_primes (by decide) (s.pr i)).mpr (s.large i).ne
  have b (i) : nb 5 (q i) = 0 := by
    rw [← five _ (s.pr i) (s.large i),nb_zero]
    exact ⟨g i,by simpa [Root,sq] using (s.root i).symm⟩
  have sq : IsSquare (mag q 0 w : ZMod 5) := by
    rw [← nb_zero]
    simp only [mag,ite_true,one_mul,nb_prod (by decide : Nat.Prime 5) q co,b,mul_zero,sum_const_zero]
  have unit := s.off_support w a (p := 5) (fun i => (s.large i).ne)
  have hn : PadicInt.toZMod (scalar q a 0 w : ℤ_[5]) ≠ 0 := by
    rw [ne_eq,← small_iff, PadicInt.isUnit_iff.mp unit]
    simp
  rw [← PadicInt.coe_intCast,unit_square (by decide) hn,map_intCast,scalar,Int.cast_mul,Int.cast_natCast]
  exact IsSquare.mul (by rcases binary a with rfl|rfl <;> decide) sq

theorem four (a : F) :
    (scalar q a 0 w : ZMod 4) = (sign (a + dot (eps ∘ q) w) : ZMod 4) := by
  have ind (S : Finset J) :
      (↑(∏ j ∈ S, if w j = 0 then 1 else q j : ℕ) : ZMod 4) =
      (sign (∑ j ∈ S, eps (q j) * w j) : ZMod 4) := by
    induction S using Finset.induction_on with
    | empty => simp [sign]
    | @insert i S hi ih =>
      rw [prod_insert hi,sum_insert hi,Nat.cast_mul,ih,sign_add,Int.cast_mul]
      congr 1
      rcases binary (w i) with e|e
      · simp [e,sign]
      · simpa [e] using prime_mod_four (s.pr i) (by have := s.large i;omega)
  simp only [scalar,mag,ite_true,one_mul,Int.cast_mul,Int.cast_natCast,ind,sign_add,dot,
    Function.comp_apply]

theorem dyadic (a : F) : atTwoSource (scalar q a 0 w) ↔ a = dot (eps ∘ q) w := by
  by_cases e : a = dot (eps ∘ q) w
  · exact iff_of_true (one_mod_four (by rw [s.four,e,twice];decide)) e
  · have ne : a + dot (eps ∘ q) w ≠ 0 :=
      fun h => e (add_right_cancel (h.trans (twice _).symm))
    exact iff_of_false (minus_mod_four (by rw [s.four];simp [sign,ne])) e

theorem all_target (a : F) : atTwoTarget (scalar q a 0 w) :=
  target_odd (by rw [s.four]; exact sign_cases _)

end SplitData

/-- Tests on the displayed representatives only. In particular this
definition itself asserts nothing about the image of a Kummer map. -/
def scalarTests (D : ℕ) (q : J → ℕ) (w : J → F) (a c : F) : Prop :=
  (if c = 0 then 0 < (scalar q a 0 w : ℝ) ∧ atTwoTarget (scalar q a 0 w)
   else atTwoSource (scalar q a 0 w)) ∧
  IsSquare (scalar q a 0 w : ℚ_[5]) ∧
  (∀ (p : ℕ) [Fact p.Prime], (∀ j, p ≠ q j) → IsUnit (scalar q a 0 w : ℤ_[p])) ∧
  passes D q w a c

theorem all_places {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {f : Site n I → ℕ} (s : Aligned o L f D) (w : Column n I) (a : F) :
    (scalarTests D f w a 0 ↔ a = 0 ∧ ∃ v : Vec n, w = embed L (v,0)) ∧
    (scalarTests D f w a 1 ↔ a = dot (eps ∘ f) w ∧ ∃ k : Vec n, w = embed L (0,k)) := by
  obtain ⟨u,h⟩ := from_aligned s
  have units : ∀ (p : ℕ) [Fact p.Prime], (∀ j, p ≠ f j) → IsUnit (scalar f a 0 w : ℤ_[p]) :=
    fun _ _ => h.off_support w a
  simp only [scalarTests,h.at_five w a,and_iff_right units,true_and,h.all_target w a,and_true,ite_true,
    one_ne_zero,ite_false,h.infinity,h.dyadic]
  constructor
  · exact and_congr_right fun e => e.symm ▸ (split_spaces s w).1
  · exact and_congr_right fun e => e.symm ▸ (split_spaces s w).2

end
end CasselsRelations.Arith
