import PolarGood

/-! At p dividing U, the order of the polar expression is odd
precisely when the two points have the same branch. -/
namespace FourSelmer.Short.Polar
open scoped Classical
variable {A U p : ℕ} {d d' : Local A U} (a : Reduced d) (b : Reduced d')
  {s : ℤ} (d₀ : Local A U)

def index (p : ℕ) : ℕ :=
  if (a.x:ZMod p)+d₀.r p*a.y=0 then 1 else 0

lemma alternative (hp : p ∈ U.primeFactors) :
    (index a d₀ p = 0 ∧ (a.x:ZMod p) = d₀.r p*a.y) ∨
    (index a d₀ p = 1 ∧ (a.x:ZMod p) = -(d₀.r p*a.y)) := by
  unfold index
  split
  · next he => exact Or.inr ⟨rfl,eq_neg_iff_add_eq_zero.mpr he⟩
  · next he => exact Or.inl ⟨rfl,not_not.mp (mt (a.branches hp (d₀.hr p hp)).mpr he)⟩

lemma polar_split (hp : p ∈ U.primeFactors) :
    (index a d₀ p = index b d₀ p ∧ (X a b:ZMod p) = (Y a b:ZMod p)) ∨
    (index a d₀ p + index b d₀ p = 1 ∧ (X a b:ZMod p) = -(Y a b:ZMod p)) := by
  have h : d₀.r p*d₀.r p = (A:ZMod p) := by rw [← sq,d₀.hr p hp]
  have hm : d₀.r p*a.y*(d₀.r p*b.y) = (Y a b:ZMod p) := by
    simp only [Y,Int.cast_mul,Int.cast_natCast]
    rw [←h]
    ring
  rcases alternative a d₀ hp with ⟨ha,ha'⟩|⟨ha,ha'⟩ <;>
    rcases alternative b d₀ hp with ⟨hb,hb'⟩|⟨hb,hb'⟩ <;>
    simp only [ha,hb,X,Int.cast_mul,ha',hb',neg_mul,mul_neg,neg_neg,hm] <;> simp

theorem marked (hs : s^2 = 1) (hp : p ∈ U.primeFactors) (hl : L a b s ≠ 0) :
    (ord p (L a b s) + U.factorization p + index a d₀ p + index b d₀ p) % 2 = 0 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pu := Nat.dvd_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨pp⟩
  have hz : (Z a b s:ZMod p) = 0 := by
    simp only [Z,Int.cast_mul,Int.cast_natCast,
      (CharP.cast_eq_zero_iff (ZMod p) p U).mpr pu,zero_mul]
  have he : 2 * (Y a b:ZMod p) ≠ 0 := by
    simp only [Y,Int.cast_mul,Int.cast_natCast]
    exact mul_ne_zero (Reduced.two_ne d hp)
      (mul_ne_zero (mul_ne_zero (Reduced.unitA d hp) (a.nonzero hp).2) (b.nonzero hp).2)
  have hu := Nat.factorization_eq_one_of_squarefree d.freeU pp pu
  rcases polar_split a b d₀ hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hn : (N a b s:ZMod p) ≠ 0 := by
      rw [N,Int.cast_sub,Int.cast_add,h₂,hz,sub_zero,←two_mul]
      exact he
    rw [via hl hn (LN a b s hs)]
    omega
  · have hl' : (L a b s:ZMod p) ≠ 0 := by
      rw [L,Int.cast_sub,Int.cast_sub,h₂,hz,sub_zero,neg_sub_left,
        ←two_mul]
      exact neg_ne_zero.mpr he
    rw [ord0 hl']
    omega

#print axioms marked
end FourSelmer.Short.Polar
