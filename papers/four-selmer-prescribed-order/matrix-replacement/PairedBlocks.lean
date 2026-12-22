import TapeLaw
/-! Restrict a given alternating pairing to the two summands and
identify its radical without assigning a rank to the mixed block. -/
open Finset Module FourSelmer.Flip FourSelmer.Reduction
  FourSelmer.Replace FourSelmer.TestLaw FourSelmer.Raw
noncomputable section
namespace FourSelmer.Chart
variable {n a b : ℕ}
abbrev Space (a b : ℕ) := Vec a × Vec b
abbrev Form (a b : ℕ) := forms F (Space a b)
def first (B : Form a b) : Ax a :=
  ⟨LinearMap.BilinForm.comp B.val (LinearMap.inl _ _ _) (LinearMap.inl _ _ _),
     fun x => B.property (x,0)⟩
def second (B : Form a b) : Ax b :=
  ⟨LinearMap.BilinForm.comp B.val (LinearMap.inr _ _ _) (LinearMap.inr _ _ _),
     fun y => B.property (0,y)⟩
def mixed (B : Form a b) : Mixed a b :=
  (LinearMap.inl F (Vec a) (Vec b)).dualMap.comp (B.val.comp (LinearMap.inr _ _ _))

theorem zero_sum (x y : F) : x+y = 0 ↔ x=y := by
  exact ⟨fun h => add_right_cancel (h.trans (twice y).symm), fun h => by rw [h,twice]⟩

lemma radical_iff (B : Form a b) (v : Space a b) :
    (∀ w, B.val v w = 0) ↔
      (first B).val v.1 = mixed B v.2 ∧ (mixed B).flip v.1 = (second B).val v.2 := by
  have split (u : Space a b) : u = (u.1,0) + (0,u.2) := by simp
  have hW (x : Vec a) :
      B.val v (x,0) = (first B).val v.1 x + mixed B v.2 x := by
    conv_lhs => rw [split v,map_add,LinearMap.add_apply]
    rfl
  have hY (y : Vec b) :
      B.val v (0,y) = (mixed B).flip v.1 y + (second B).val v.2 y := by
    conv_lhs => rw [split v,map_add,LinearMap.add_apply,polar B (v.1,0) (0,y)]
    rfl
  constructor
  · intro h
    exact ⟨LinearMap.ext fun x => (zero_sum _ _).mp ((hW x).symm.trans (h _)),
      LinearMap.ext fun y => (zero_sum _ _).mp ((hY y).symm.trans (h _))⟩
  · rintro ⟨hw,hy⟩ w
    rw [split w,map_add,hW,hY,hw,hy,twice,twice,add_zero]

def radical (B : Form a b) := {v : Space a b // ∀ w, B.val v w = 0}

theorem radical_card (B : Form a b) :
    Nat.card (radical B) = countRad (mixed B) (first B) (second B) :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (radical_iff B))

def entries (e : Fin a ↪o Fin n) (g : Fin b ↪o Fin n) (B : Form a b) : Tape n :=
  write e g (first B) (second B)

lemma tape_value (e : Fin a ↪o Fin n) (g : Fin b ↪o Fin n) (B : Form a b) (f : ℕ → ℂ) :
    evaluate e g (mixed B) f (entries e g B) = f (Nat.card (radical B)) := by
  rw [evaluate,entries,decode_write,radical_card]

#print axioms radical_iff
#print axioms tape_value
end FourSelmer.Chart
