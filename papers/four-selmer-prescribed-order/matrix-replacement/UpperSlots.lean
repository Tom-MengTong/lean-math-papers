import HybridBound
import BlockEstimate

/-! A single slot array for the two blocks of the actual paired space.
Only edges with distinct active endpoints are read. Their first positions
are their *earlier* endpoints in the replacement order. -/

open Finset Module LinearMap Matrix FourSelmer.Flip FourSelmer.Reduction
  FourSelmer.Replace FourSelmer.TestLaw
noncomputable section
namespace FourSelmer.Chart

variable {n a b : ℕ}
abbrev Side (n : ℕ) := Fin n ⊕ Fin n
abbrev Tape (n : ℕ) := ArrayBits n (Side n)
abbrev Ax (a : ℕ) := forms F (Vec a)
abbrev Board (n : ℕ) := Fin n → Fin n → F

def read (e : Fin a ↪o Fin n) (z : Board n) : Al a :=
  ⟨Matrix.of (fun i j => if i < j then z (e i) (e j)
    else if j < i then z (e j) (e i) else 0), by
    constructor
    · ext i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h,not_lt_of_ge h.le]
      · subst j; simp
      · simp [h,not_lt_of_ge h.le]
    · intro i; simp⟩

def encode (e : Fin a ↪o Fin n) (U : Al a) : Board n :=
  Function.extend e (fun i => Function.extend e (U.val i) 0) 0

@[simp] lemma encode_apply (e : Fin a ↪o Fin n) (U : Al a) (i j : Fin a) :
    encode e U (e i) (e j) = U.val i j := by
  rw [encode,e.injective.extend_apply,e.injective.extend_apply]

@[simp] lemma read_encode (e : Fin a ↪o Fin n) (U : Al a) :
    read e (encode e U) = U := by
  apply Subtype.ext
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [read,h]
  · subst j; simp [read,U.property.2]
  · simp [read,h,not_lt_of_ge h.le,U.property.1.apply]

lemma chosen_add (e : Fin a ↪o Fin n) (z z' : Board n) :
    chosen (read e (z+z')) = chosen (read e z) + chosen (read e z') := by
  apply (matrices (Pi.basisFun F (Fin a))).injective
  rw [show ∀ U : Al a, matrices (Pi.basisFun F (Fin a)) (chosen U) = U from
    fun U => Equiv.apply_symm_apply _ U]
  apply Subtype.ext
  let g := BilinForm.toMatrix (Pi.basisFun F (Fin a))
  change (read e (z+z')).val = g ((chosen (read e z)).val + (chosen (read e z')).val)
  have hc (U : Al a) : g (chosen U).val = U.val :=
    congrArg Subtype.val ((matrices (Pi.basisFun F (Fin a))).apply_symm_apply U)
  rw [map_add,hc,hc]
  ext i j
  change (read e (z+z')).val i j = (read e z).val i j + (read e z').val i j
  by_cases h : i < j <;> by_cases k : j < i <;> simp [read,h,k]

def decode (e : Fin a ↪o Fin n) (g : Fin b ↪o Fin n) (z : Tape n) : Ax a × Ax b :=
  (chosen (read e (fun i j => z i (.inl j))), chosen (read g (fun i j => z i (.inr j))))

def write (e : Fin a ↪o Fin n) (g : Fin b ↪o Fin n) (U : Ax a) (V : Ax b) : Tape n :=
  fun i => Sum.elim (encode e (matrices (Pi.basisFun F _) U) i)
    (encode g (matrices (Pi.basisFun F _) V) i)

@[simp] lemma decode_write (e : Fin a ↪o Fin n) (g : Fin b ↪o Fin n)
    (U : Ax a) (V : Ax b) : decode e g (write e g U V) = (U,V) := by
  change (chosen (read e (encode e _)),chosen (read g (encode g _))) = _
  rw [read_encode,read_encode]
  exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)

lemma decode_add (e : Fin a ↪o Fin n) (g : Fin b ↪o Fin n) (z z' : Tape n) :
    decode e g (z+z') = decode e g z + decode e g z' :=
  Prod.ext (chosen_add e (fun i j => z i (.inl j)) (fun i j => z' i (.inl j)))
    (chosen_add g (fun i j => z i (.inr j)) (fun i j => z' i (.inr j)))

#print axioms decode_write
#print axioms decode_add
end FourSelmer.Chart
