import Separation
import ResidueMass

/-! Translate the character columns in the affine family into the
separating support criterion. -/

open Finset
namespace FourSelmer
noncomputable section

def bit (s q : ℕ) : F₂ := if jacobiSym (s:ℤ) q = 1 then 0 else 1

def column (P : Finset ℕ) (q : ℕ) : Vec :=
  fun i => if i ∈ P then bit i q else 0

def selected (n : ℕ) (l : List ℕ) : Set Vec :=
  {v | ∃ q ∈ l, jacobiSym (n:ℤ) q = 1 ∧ v = column n.primeFactors q}

def Spans (n : ℕ) (l : List ℕ) : Prop :=
  Submodule.span F₂ (selected n l) = plane n.primeFactors

def signBit (x : F₂) : ℤ := if x = 0 then 1 else -1

theorem signBit_add : ∀ x y : F₂, signBit (x + y) = signBit x * signBit y := by decide

theorem symbol_nonzero {s q : ℕ} (hs : s.Coprime q) :
    jacobiSym (s:ℤ) q ≠ 0 := by
  intro h
  exact (jacobiSym.eq_zero_iff.mp h).2 (by
    simpa only [Int.gcd_eq_natAbs,Int.natAbs_natCast] using hs.gcd_eq_one)

theorem sign_bit {s q : ℕ} (hs : s.Coprime q) :
    jacobiSym (s:ℤ) q = signBit (bit s q) := by
  rcases jacobiSym.trichotomy s q with h|h|h
  · exact False.elim (symbol_nonzero hs h)
  · simp [h,bit,signBit]
  · simp [h,bit,signBit]

theorem sign_product {P : Finset ℕ} {q : ℕ} (hc : (modulus P).Coprime q) :
    jacobiSym (modulus P:ℤ) q = signBit (∑ s ∈ P, bit s q) := by
  induction P using Finset.induction_on with
  | empty => simp [modulus,signBit,jacobiSym.one_left]
  | @insert s P hs ih =>
    have he : modulus (insert s P) = s * modulus P := by rw [modulus,prod_insert hs]; rfl
    rw [he] at hc
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_left.mp hc
    rw [he,Int.natCast_mul,jacobiSym.mul_left,sign_bit h₁,ih h₂,sum_insert hs,signBit_add]

theorem subproduct {R P : Finset ℕ} (hs : R ⊆ P) {q : ℕ}
    (hc : (modulus P).Coprime q) :
    jacobiSym (modulus R:ℤ) q = signBit (∑ s ∈ R, column P q s) := by
  have hd : modulus R ∣ modulus P := prod_dvd_prod_of_subset _ _ id hs
  rw [sign_product (hc.of_dvd_left hd)]
  refine congrArg signBit (sum_congr rfl fun i hi => ?_)
  simp [column,hs hi]

theorem selected_in_plane {n : ℕ} {l : List ℕ} (hs : Squarefree n)
    (hc : ∀ q ∈ l, n.Coprime q) :
    selected n l ⊆ (plane n.primeFactors : Set Vec) := by
  rintro _ ⟨q,hq,hpos,rfl⟩
  refine ⟨fun i hi => by simp [column,hi],?_⟩
  have he : modulus n.primeFactors = n := Nat.prod_primeFactors_of_squarefree hs
  have hh := subproduct (Subset.refl n.primeFactors)
    (show (modulus n.primeFactors).Coprime q from by rw [he]; exact hc q hq)
  rw [he,hpos,signBit] at hh
  split at hh
  · assumption
  · contradiction

theorem support_of_failure {n : ℕ} {l : List ℕ} (hs : Squarefree n)
    (hc : ∀ q ∈ l, n.Coprime q) (hf : ¬ Spans n l) :
    ∃ R : Finset ℕ, R ⊆ n.primeFactors ∧ R.Nonempty ∧
      (n.primeFactors \ R).Nonempty ∧ ∀ q ∈ l, jacobiSym (n:ℤ) q = 1 →
        jacobiSym (modulus R:ℤ) q = 1 := by
  obtain ⟨R,hR,hr,ht,H⟩ := separating_support (selected_in_plane hs hc) hf
  refine ⟨R,hR,hr,ht,fun q hq he => ?_⟩
  have hn : modulus n.primeFactors = n := Nat.prod_primeFactors_of_squarefree hs
  have hc' : (modulus n.primeFactors).Coprime q := by rw [hn]; exact hc q hq
  rw [subproduct hR hc',H _ ⟨q,hq,he,rfl⟩]
  rfl

#print axioms support_of_failure
end
end FourSelmer
