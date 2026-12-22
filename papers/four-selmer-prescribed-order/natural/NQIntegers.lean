import NQAll

/-! Use genuine signed integer intervals at the endpoints of the
transfer. The boolean flag requires squarefreeness when true. -/
open Finset FourSelmer.Walk
noncomputable section
open scoped Classical
namespace FourSelmer.Sieve

def value (x : Signed) : ℤ := if x.1 then x.2 else -(x.2:ℤ)
def points (sf : Bool) (H : ℕ) : Finset ℤ :=
  ((Icc (-(H:ℤ)) (H:ℤ)).erase 0).filter fun d => sf = true → Squarefree d
def pairs (sf : Bool) (H : ℕ) := if sf then sfBox H else signedBox H

lemma value_abs (s : Signed) : (value s).natAbs = s.2 := by
  rw [value];split <;> simp

lemma value_stretch (u : ℕ) (x : Signed) :
    value (stretch u x) = (u:ℤ)^2*value x := by
  simp only [value,stretch,Nat.cast_mul,Nat.cast_pow]
  split <;> simp

lemma pairs_mem {H : ℕ} {sf : Bool} {x : Signed} :
    x ∈ pairs sf H ↔ (0<x.2 ∧ x.2 ≤ H) ∧ (sf = true → Squarefree x.2) := by
  cases sf <;> simp [pairs,signed_mem,sf_mem]

lemma points_mem {H : ℕ} {sf : Bool} {d : ℤ} :
    d ∈ points sf H ↔ (d≠0 ∧ d.natAbs ≤ H) ∧ (sf = true → Squarefree d) := by
  simp only [points,mem_filter,mem_erase,mem_Icc]
  rw [←abs_le,←Int.natCast_natAbs,Nat.cast_le]

lemma via_value {H : ℕ} {sf : Bool} {x : Signed} :
    value x ∈ points sf H ↔ x ∈ pairs sf H := by
  rw [points_mem, pairs_mem, ← Int.natAbs_pos,←Int.squarefree_natAbs,value_abs]

lemma value_inj {H : ℕ} {sf : Bool} {x y : Signed} (u : x ∈ pairs sf H)
    (e : value x=value y) : x=y := by
  have n : x.2 = y.2 := by rw [←value_abs x,e,value_abs]
  have p := (pairs_mem.mp u).1.1
  refine Prod.ext ?_ n
  unfold value at e
  rw [←n] at e
  cases a : x.1 <;> cases b : y.1 <;> simp [a,b] at e ⊢ <;> omega

def encode (d : ℤ) : Signed := (decide (0 ≤ d),d.natAbs)
lemma decode (d : ℤ) : value (encode d) = d := by
  simp only [value,encode,decide_eq_true_eq,Int.natCast_natAbs]
  split
  · rename_i p;exact abs_of_nonneg p
  rename_i p;rw [abs_of_neg (not_le.mp p),neg_neg]

lemma pair_sum (sf : Bool) (H : ℕ) (f : ℤ → ℝ) :
    ∑ s ∈ pairs sf H, f (value s) = ∑ d ∈ points sf H, f d := by
  apply sum_bij (fun s _ => value s)
  · exact fun _ h => via_value.mpr h
  · exact fun _ h _ _ w => value_inj h w
  · exact fun d h => ⟨encode d,via_value.mp (by rwa [decode]),decode d⟩
  intros;rfl

lemma card_eq (sf : Bool) (H : ℕ) : (points sf H).card=(pairs sf H).card := by
  simpa using (pair_sum sf H (fun _ => 1)).symm

lemma integer_sample (sf : Bool) (f : ℤ → Path) :
    sample (points sf) f = sample (pairs sf) (f ∘ value) := by
  funext H U
  rw [sample,sample,card_eq]
  exact congrArg (· / ((pairs sf H).card:ℝ))
    (pair_sum sf H (fun d => if f d ∈ U then (1:ℝ) else 0)).symm

def TwistInvariant (f : ℤ → Path) :=
  ∀ u : ℕ, 0 < u → ∀ d : ℤ, d ≠ 0 → f ((u:ℤ)^2*d) = f d

lemma invariant_signed {f : ℤ → Path} (g : TwistInvariant f) :
    Invariant (f ∘ value) := by
  intro u p s h
  rw [Function.comp_apply,value_stretch]
  exact g _ p _ (Int.natAbs_pos.mp (by rwa [value_abs]))

#print axioms integer_sample
#print axioms invariant_signed
end FourSelmer.Sieve
