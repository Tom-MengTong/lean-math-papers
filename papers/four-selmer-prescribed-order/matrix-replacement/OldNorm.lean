import PrimeBox

/-! Norm availability for -1, 2, and for any odd prime square at
every factor of A. Only the square box and the proved short lattice
lemma are used. -/
open Finset FourSelmer.NormGrid FourSelmer.Short
namespace FourSelmer.Place
noncomputable section
open scoped Classical
variable {q h A : ℕ} {x y : ℚ} {d : ℤ} {I Q : Finset ℕ}

def Has (A : ℕ) (x : ℚ) : Prop := ∃ a : Point A, a.N = x

def select (A : ℕ) (x : ℚ) : Point A :=
  if h : Has A x then h.choose else Point.one A

lemma Has.spec (h : Has A x) : (select A x).N = x := by
  rw [select,dite_eq_left h]; exact h.choose_spec

lemma Has.mul (hx : Has A x) (hy : Has A y) : Has A (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨c,rfl⟩ := hy
  exact ⟨_,Point.N_mul a c⟩

lemma has_one (A : ℕ) : Has A 1 := ⟨_,Point.N_one⟩

lemma represented (hs : ¬IsSquare A) (hd : d ≠ 0)
    (e : ∃ x y : ℤ, x^2 - d*y^2 = A) : Has A d := by
  obtain ⟨x,y,he⟩ := e
  have hy : y ≠ 0 := by
    intro hy
    simp only [hy,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at he
    have hh := (Int.natAbs_sq x).trans he
    apply hs; exact ⟨x.natAbs,by rw [←sq]; exact_mod_cast hh.symm⟩
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast hy
  have h : ((x:ℚ)/y)^2 - A*(1/(y:ℚ))^2 = d := by
    have h' : (x:ℚ)^2 - (d:ℚ)*(y:ℚ)^2 = A := by exact_mod_cast he
    field_simp; linear_combination h'
  exact ⟨⟨_,_,h.trans_ne (Int.cast_ne_zero.mpr hd)⟩,h⟩

lemma product_repr (e : ∀ q ∈ I, ∃ x y : ℤ, x^2 - d*y^2 = q) :
    ∃ x y : ℤ, x^2 - d*y^2 = modulus I := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1,0,by simp [modulus]⟩
  | @insert q I hn ih =>
    obtain ⟨a,b,hb⟩ := e q (mem_insert_self _ _)
    obtain ⟨x,y,h⟩ := ih (fun r hr => e r (mem_insert_of_mem hr))
    refine ⟨a*x+d*b*y,a*y+b*x,?_⟩
    rw [show modulus (insert q I) = q * modulus I from prod_insert hn,
      Int.natCast_mul,←hb,←h]
    ring

variable (H : Pool8 h Q) (hi : I ⊆ Q) (hn : I.Nonempty)
include H hi hn

lemma has_neg : Has (modulus I) (-1) := by
  rw [show (-1:ℚ) = ((-1:ℤ):ℚ) by norm_num]
  refine represented (not_square (H.basic.restrict hi) hn) (by decide) (product_repr ?_)
  intro q hq
  obtain ⟨hp,h4,_⟩ := H.basic q (hi hq)
  let _ : Fact q.Prime := ⟨hp⟩
  refine represent_neg hp (ZMod.isSquare_of_jacobiSym_eq_one ?_)
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one h4)),
    ZMod.χ₄_nat_one_mod_four h4]

lemma has_two : Has (modulus I) 2 := by
  rw [show (2:ℚ) = ((2:ℤ):ℚ) by norm_num]
  refine represented (not_square (H.basic.restrict hi) hn) (by decide) (product_repr ?_)
  intro q hq
  have hp := (H.basic q (hi hq)).1
  let _ : Fact q.Prime := ⟨hp⟩
  refine represent_two hp (ZMod.isSquare_of_jacobiSym_eq_one ?_)
  have he := H.two (hi hq)
  unfold jac symbol at he
  exact_mod_cast he

theorem has_odd (hp : q.Prime) (ho : Odd q)
    (he : ∀ s ∈ I, jacobiSym (q:ℤ) s = 1) : Has (modulus I) q := by
  let z := (left_conditions hp he).localData (H.basic.restrict hi) hn hp.squarefree ho choices
  obtain ⟨w⟩ := z.solution
  exact ⟨_,Point.reduced_N w.toReduced⟩

#print axioms has_neg
#print axioms has_two
#print axioms has_odd
end
end FourSelmer.Place
