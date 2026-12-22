import PYContact

/-! Deterministic parity assigned to every character cell. -/
noncomputable section
open Finset FourSelmer.Change FourSelmer.Sieve FourSelmer.Walk
namespace FourSelmer.Reflection

variable {B : ℕ} {g : ℤ → Path} {b : Parity}

/-- A label has at least one member with the indicated parity. -/
def Witness (B : ℕ) (g : ℤ → Path) (b : Parity) : Prop :=
  ∀ i ∈ cells B, ∃ x, member B i x ∧ bit g (value (row i x)) = b i

/-- A label has the same parity for all its members. -/
def Exact (B : ℕ) (g : ℤ → Path) (b : Parity) : Prop :=
  ∀ i ∈ cells B, ∀ x, member B i x → bit g (value (row i x)) = b i

lemma indexed_cell (L : Level B) {d n : ℕ} (i : d ∈ B.divisors) (t : n ∈ arena B)
    (s : Bool) : (s,d,key B n) ∈ cells B :=
  index_mem.mpr ⟨Nat.mem_divisors.mp i,label_hit L (arena_info L t).1⟩

lemma Witness.different (h : Witness B g b) (L : Level B) (r : Reverses B g)
    {d n : ℕ} (i : d ∈ B.divisors) (t : n ∈ arena B) (s : Bool) :
    b (s,d,key B n) ≠ b (!s,d,key B (4*B-n)) := by
  obtain ⟨x,hx,e⟩ := h _ (indexed_cell L i t s)
  obtain ⟨y,hy,f⟩ := h _ (indexed_cell L i (reflect L t) (!s))
  rw [← e,← f]
  exact opposite_both L r i t hx hy

lemma Witness.constant (h : Witness B g b) (L : Level B) (r : Reverses B g) :
    Exact B g b := by
  rintro ⟨s,d,j⟩ g0 x u
  have i : d ∈ B.divisors := Nat.mem_divisors.mpr (index_mem.mp g0).1
  obtain ⟨n,t,e⟩ := mem_image.mp (index_mem.mp g0).2
  change key B n = j at e
  subst j
  obtain ⟨y,hy,f⟩ := h _ (indexed_cell L i (reflect L t) (!s))
  have z := opposite_both L r i t u hy
  rw [f] at z
  exact (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a=b) _ _ _ z
    (h.different L r i t s)

lemma Witness.half (h : Witness B g b) (L : Level B) (r : Reverses B g) :
    ratio B b = 1/2 :=
  balanced L b (fun _ i s _ t => h.different L r i t s)

theorem assign (L : Level B) (r : Reverses B g) :
    ∃ b, Exact B g b ∧ ratio B b = 1/2 := by
  choose! x hx using (fun (i : Index) (v : i ∈ cells B) => inhabitants L v)
  let b := fun i => bit g (value (row i (x i)))
  have t : Witness B g b := fun i v => ⟨x i,hx i v,rfl⟩
  exact ⟨b,t.constant L r,t.half L r⟩

#print axioms assign
end FourSelmer.Reflection
