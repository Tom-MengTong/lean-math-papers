import InsertFacts

/-! A finite reader of the factors in the internal entries. The
Y source and the borrowed part of its target are allowed to overlap.
Only at a prime of overlap is the variable finite reading not needed. -/
open Finset Real FourSelmer.Replace FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {h n q p U : ℕ} {I Q : Finset ℕ} {r : List ℕ} {j : Fin (n+1)}
  {l k : ℤ} {g : Gate Q l k} {S : Finset ℕ} {m : ℕ → ℕ}

def reading (b : Choices) (h : ℕ) (I : Finset ℕ) (U q : ℕ) : ℂ :=
  if a : I.Nonempty ∧ Pool ⌊cutoff h⌋₊ I ∧ Eligible I U then
    value (a.2.2.conditions.localData a.2.1 a.1 a.2.2.free a.2.2.odd b)
      (b.atPrime (modulus I) q)
  else 1

lemma reading_le (b : Choices) (h : ℕ) (I : Finset ℕ) (U q : ℕ) :
    ‖reading b h I U q‖ ≤ 1 := by
  unfold reading
  split
  · exact value_bound _ _
  · simp

@[simp] lemma reading_empty (b : Choices) (h U q : ℕ) :
    reading b h ∅ U q = 1 := by simp [reading]

theorem onDeleted_realizes (b : Choices) (H : Pool8 h Q) (hn : n+1 = 2*h)
    (hr : r ∈ tuples n Q) (hi : I ⊆ r.toFinset) (hne : I.Nonempty)
    (hg : ∀ q ∈ Q, g.allow q → putAt j (r,q) ∈ tuples (n+1) Q)
    (hc : ∀ p ∈ S, Eligible I (m p)) :
    (onDeleted b H hn hr hi hne hg hc).realizes (fun p => reading b h I (m p)) := by
  intro p hp q hq hs
  change reading b h I (m p) q = _
  rw [reading,dite_eq_left ⟨hne,H.basic.restrict (deleted_support hr hi),hc p hp⟩]
  rfl

/-- Fixed signs depend on the chosen list of source primes and the
target prime. Only the overlap sign may also use the norm argument U. -/
structure ReadingTable where
  root : Choices
  w : Finset ℕ → ℕ → Bit
  y : Finset ℕ → ℕ → Bit
  overlap : Finset ℕ → ℕ → ℕ → Bit

def extended (f : ℕ → ℂ) (m : ℕ) := ∏ q ∈ m.primeFactors, f q
lemma extended_prime (f : ℕ → ℂ) (hp : p.Prime) : extended f p = f p := by
  simp [extended,hp.primeFactors]

lemma extended_at {Z : ℕ} (f : ℕ → ℂ) (hi : Pool Z I) :
    extended f (modulus I) = ∏ q ∈ I, f q := by rw [extended, factors_eq hi]

lemma extended_mul {Z : ℕ} (f : ℕ → ℂ) (hi : Pool Z I)
    (hq : q.Prime) (ht : q ∉ I) :
    extended f (q*modulus I) = extended f (modulus I) * extended f q := by
  have hf : (q*modulus I).primeFactors = insert q I := by
    rw [show q*modulus I = ∏ a ∈ insert q I, a by rw [prod_insert ht]; rfl]
    exact Nat.primeFactors_prod fun _ ha => (mem_insert.mp ha).elim (fun e => e.symm ▸ hq)
      fun h => (hi _ h).1
  rw [extended_prime f hq,extended_at f hi,extended,hf,prod_insert ht,mul_comm]

lemma extended_le {f : ℕ → ℂ} (hf : ∀ q, ‖f q‖ ≤ 1) (m : ℕ) : ‖extended f m‖ ≤ 1 := by
  rw [extended,norm_prod]
  simpa only [prod_const_one] using prod_le_prod₀ (s:=m.primeFactors) (fun i _ => norm_nonneg (f i)) (g:=fun _ => (1:ℝ)) (fun q _ => hf q)

namespace ReadingTable
variable (a : ReadingTable)
def wSign (I : Finset ℕ) (q : ℕ) := if I = ∅ then (1:ℂ) else sgn (a.w I q)
def ySign (I : Finset ℕ) (q : ℕ) := if I = ∅ then (1:ℂ) else sgn (a.y I q)
def yRead (h : ℕ) (I : Finset ℕ) (U q : ℕ) :=
  if q ∈ I then sgn (a.overlap I U q) else reading a.root h I U q

def W (h : ℕ) (I : Finset ℕ) (p q : ℕ) := reading a.root h I p q * a.wSign I q
def Y (h : ℕ) (I : Finset ℕ) (U q : ℕ) := a.yRead h I U q * a.ySign I q

@[simp] lemma wSign_norm (I : Finset ℕ) (q : ℕ) : ‖a.wSign I q‖ = 1 := by
  unfold wSign; split <;> simp
@[simp] lemma ySign_norm (I : Finset ℕ) (q : ℕ) : ‖a.ySign I q‖ = 1 := by
  unfold ySign; split <;> simp
lemma yRead_le (h : ℕ) (I : Finset ℕ) (U q : ℕ) : ‖a.yRead h I U q‖ ≤ 1 := by
  unfold yRead; split
  · simp
  · exact reading_le _ _ _ _ _
@[simp] lemma W_empty (h p q : ℕ) : a.W h ∅ p q = 1 := by simp [W,wSign]
@[simp] lemma Y_empty (h U q : ℕ) : a.Y h ∅ U q = 1 := by simp [Y,yRead,ySign]

end ReadingTable
#print axioms onDeleted_realizes
#print axioms extended_mul
end
end FourSelmer.NormGrid
