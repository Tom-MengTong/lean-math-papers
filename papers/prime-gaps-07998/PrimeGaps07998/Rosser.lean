import PrimeGaps07998.PotentialRates
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Actual, signed Rosser weights. Only the selected odd prefixes face
the upper test. Multiplying by a new largest prime switches the parity
of every smaller prefix. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Envelope Finset
variable {p q n : ℕ} {P : Finset ℕ} {X : ℝ} {u : Bool}

def before (P : Finset ℕ) (p : ℕ) := P.filter (p < ·)
def turn (u : Bool) (k : ℕ) := if k % 2 = 0 then u else !u
def Good (u : Bool) (X : ℝ) (P : Finset ℕ) :=
  ∀ p ∈ P, turn u (before P p).card = true →
    level (before P p) + Envelope.cutoff*Height.cost p ≤ X

def sign (P : Finset ℕ) := (-1:ℝ)^P.card
open scoped Classical in
def coeff (u : Bool) (X : ℝ) (P : Finset ℕ) := if Good u X P then sign P else 0
def mass (u : Bool) (X : ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ P ∈ (small n).powerset, coeff u X P * ∏ p ∈ P, f p
def free (n : ℕ) (f : ℕ → ℝ) := ∏ p ∈ small n, (1-f p)

theorem turn_succ (u : Bool) (k : ℕ) : turn u (k+1) = turn (!u) k := by
  unfold turn
  split_ifs <;> try omega
  all_goals simp

theorem above (hP : ∀ q ∈ P, q < p) : before (insert p P) p = ∅ := by
  ext q
  simp only [before,mem_filter,mem_insert,notMem_empty,iff_false]
  rintro ⟨rfl|h,hq⟩
  · exact lt_irrefl _ hq
  · exact (hP _ h).not_ge hq.le

theorem inside (h : q < p) : before (insert p P) q = insert p (before P q) := by
  simp [before,filter_insert,h]

theorem good_add (hP : ∀ q ∈ P, q < p) :
    Good u X (insert p P) ↔
    (u = true → Envelope.cutoff*Height.cost p ≤ X) ∧ Good (!u) (X-Height.cost p) P := by
  have hp : p ∉ P := fun h => (hP p h).false
  have hn (q : ℕ) : p ∉ before P q := fun h => hp (mem_filter.mp h).1
  unfold Good
  rw [forall_mem_insert,above hP]
  simp only [card_empty,show turn u 0 = u by simp [turn],
    show level ∅ = 0 by simp [level],zero_add]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  rw [inside (hP q hq),card_insert_of_notMem (hn _),turn_succ]
  have he : level (insert p (before P q)) = Height.cost p + level (before P q) :=
    sum_insert (hn _)
  rw [he]
  exact imp_congr_right fun _ => by constructor <;> intro <;> linarith

theorem coeff_add (hP : ∀ q ∈ P, q < p) :
    coeff u X (insert p P) =
    if u = true ∧ X < Envelope.cutoff*Height.cost p then 0 else -coeff (!u) (X-Height.cost p) P := by
  classical
  have hp : p ∉ P := fun h => (hP p h).false
  unfold coeff sign
  simp only [good_add hP,card_insert_of_notMem hp,pow_succ,mul_neg_one]
  split_ifs <;> first | rfl | simp_all only [neg_zero] <;> grind

theorem mem_small : p ∈ small n ↔ p.Prime ∧ p ≤ n := by
  rw [small,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.one_le,h.2⟩,h.1⟩⟩

theorem small_skip (h : ¬ (n+1).Prime) : small (n+1) = small n := by
  ext p
  rw [mem_small,mem_small]
  grind

theorem small_add (h : (n+1).Prime) : small (n+1) = insert (n+1) (small n) := by
  ext p
  rw [mem_small,mem_insert,mem_small]
  grind

theorem new_prime (n : ℕ) : n+1 ∉ small n := by simp [mem_small]

theorem mass_add (h : (n+1).Prime) (f : ℕ → ℝ) :
    mass u X (n+1) f = mass u X n f -
      if u = true ∧ X < Envelope.cutoff*Height.cost (n+1) then 0 else
        f (n+1) * mass (!u) (X-Height.cost (n+1)) n f := by
  unfold mass
  rw [small_add h,sum_powerset_insert (new_prime n),sub_eq_add_neg]
  congr 1
  have hP (P) (hp : P ∈ (small n).powerset) : ∀ q ∈ P, q < n+1 :=
    fun _ hq => Nat.lt_succ_of_le (mem_small.mp (mem_powerset.mp hp hq)).2
  split
  · rename_i hc
    rw [neg_zero]
    exact sum_eq_zero fun P hp => by rw [coeff_add (hP _ hp),ite_eq_left hc,zero_mul]
  · rename_i hc
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    refine sum_congr rfl fun P hp => ?_
    rw [coeff_add (hP _ hp),ite_eq_right hc,
      prod_insert (notMem_mono (mem_powerset.mp hp) (new_prime n))]
    ring

theorem free_add (h : (n+1).Prime) (f : ℕ → ℝ) :
    free (n+1) f = (1-f (n+1))*free n f := by
  unfold free
  rw [small_add h,prod_insert (new_prime n)]

theorem mass_zero (f : ℕ → ℝ) : mass u X 0 f = 1 := by
  classical
  simp [mass,small,coeff,Good,sign]

end PrimeGaps.Rosser
