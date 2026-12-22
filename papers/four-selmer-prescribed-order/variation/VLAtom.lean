import PublicEntry

/-! The finite observation in the replacement estimate, including the
ordered tuple. The sampled prime itself is not a coordinate. -/
noncomputable section
open Finset FourSelmer.Replace FourSelmer.Sample FourSelmer.NormGrid
open scoped Classical
namespace FourSelmer.Chart.Observe

structure Outcome (n : ℕ) where
  m : List ℕ
  s : ℕ
  residue : ℕ
  columns : Fin m.length → Bits (Fin s)
  display : Public n
  blocks : Ax display.a × Ax display.b

variable {n : ℕ}
def flat (f : Outcome n → ℂ) : Test n :=
  fun m s x v e A => f ⟨m,s,x,v,e,A⟩

def unpack (u : Test n) (o : Outcome n) : ℂ :=
  u o.m o.s o.residue o.columns o.display o.blocks

def hit (o : Outcome n) : Test n := flat fun a => if a = o then 1 else 0

def draw (l k : ℤ) (m : List ℕ) (s p : ℕ) (d : Frame n) (z : Tape n) : Outcome n :=
  ⟨m,s,p % twist m,cols l k m s p,d.view,see d.view z⟩

def outcomes (l k : ℤ) (m : List ℕ) (G : List ℕ → Finset ℕ) (D : Data n)
    (t : ℕ → ℕ) : Finset (Outcome n) :=
  (G m).biUnion fun p => univ.image (draw l k m (t p) p (D m p))

theorem draw_mem {l k : ℤ} {m : List ℕ} {G : List ℕ → Finset ℕ} {D : Data n}
    {t : ℕ → ℕ} {p : ℕ} (hp : p ∈ G m) (z : Tape n) :
    draw l k m (t p) p (D m p) z ∈ outcomes l k m G D t :=
  mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨z,mem_univ z,rfl⟩⟩

theorem outcome_tuple {l k : ℤ} {m : List ℕ} {G : List ℕ → Finset ℕ} {D : Data n}
    {t : ℕ → ℕ} {o : Outcome n} (ho : o ∈ outcomes l k m G D t) : o.m = m := by
  obtain ⟨p,_,v⟩ := mem_biUnion.mp ho
  obtain ⟨z,_,rfl⟩ := mem_image.mp v
  rfl

theorem eval_atoms {l k : ℤ} {m : List ℕ} {G : List ℕ → Finset ℕ}
    {D : Data n} {t : ℕ → ℕ} {p : ℕ} (hp : p ∈ G m) (u : Test n) (z : Tape n) :
    ∑ o ∈ outcomes l k m G D t,
      unpack u o * probe (hit o) l k m (t p) p (D m p).view z =
      probe u l k m (t p) p (D m p).view z := by
  let a := draw l k m (t p) p (D m p) z
  change (∑ o ∈ outcomes l k m G D t, unpack u o * (if a = o then 1 else 0)) = unpack u a
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, ite_eq_left (show a ∈ outcomes l k m G D t from draw_mem hp z)]

#print axioms eval_atoms
end FourSelmer.Chart.Observe
