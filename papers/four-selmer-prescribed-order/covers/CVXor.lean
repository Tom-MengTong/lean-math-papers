import BasisSupports
/-! Linear coordinate completion, including the pivot positions. -/
open Finset FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.Pick
noncomputable section
variable {n b t U : ℕ} {m : List ℕ} {A B : Finset ℕ}

lemma physical_xor (H : Finset ℕ) (e : Fin b ↪o Fin (n+1)) (x y : Bits (Fin b)) :
    physical H e (x+y) = xorSet (physical H e x) (physical H e y) := by
  ext z
  by_cases h : ∃ i, atIndex (n+1) H (e i) = z
  · obtain ⟨i,rfl⟩ := h
    simp only [xorSet,mem_union,mem_sdiff,physical_mem,Pi.add_apply]
    have h2 : (1:Bit) + 1 = 0 := by decide
    rcases bit_zero_or_one (x i) with hx|hx <;> rcases bit_zero_or_one (y i) with hy|hy <;>
      simp [hx,hy,h2]
  · have no (v : Bits (Fin b)) : z ∉ physical H e v := by
      intro hz
      obtain ⟨i,_,hi⟩ := mem_image.mp hz
      exact h ⟨i,hi⟩
    simp [xorSet,no]

lemma completed_xor (ha : A ⊆ free t U m) (hb : B ⊆ free t U m) :
    completed t U m (xorSet A B) = xorSet (completed t U m A) (completed t U m B) := by
  unfold completed
  rw [borrow_xor ha hb]
  ext i
  by_cases h : i ∈ piv t U m
  · have na : i ∉ A := fun r => (mem_sdiff.mp (ha r)).2 h
    have nb : i ∉ B := fun r => (mem_sdiff.mp (hb r)).2 h
    simp [xorSet,na,nb]
  · have na : i ∉ borrow t U m A := fun r => h (borrow_sub _ _ _ _ r)
    have nb : i ∉ borrow t U m B := fun r => h (borrow_sub _ _ _ _ r)
    simp [xorSet,na,nb]

lemma prime_xor (nd : m.Nodup) (ha : A ⊆ range m.length) (hb : B ⊆ range m.length) :
    primes m (xorSet A B) = xorSet (primes m A) (primes m B) := by
  have diff (C D : Finset ℕ) (hc : C ⊆ range m.length) (hd : D ⊆ range m.length) :
      primes m (C \ D) = primes m C \ primes m D := by
    ext i
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨k,hk,rfl⟩,?_⟩
      intro h'
      obtain ⟨j,hj,he⟩ := mem_image.mp h'
      exact hn ((inj_entry nd (Subset.refl (range m.length)) (hd hj) (hc hk) he) ▸ hj)
    · intro h
      obtain ⟨h1,h2⟩ := mem_sdiff.mp h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h1
      exact mem_image.mpr ⟨k,mem_sdiff.mpr ⟨hk,fun h => h2 (mem_image.mpr ⟨k,h,rfl⟩)⟩,rfl⟩
  unfold xorSet
  rw [←diff A B ha hb,←diff B A hb ha]
  exact image_union _ _

lemma prod_xor (A B : Finset ℕ) :
    modulus A * modulus B = modulus (xorSet A B) * modulus (A ∩ B)^2 := by
  have r : (A \ B) ∪ (B \ A) ∪ (A ∩ B) = A ∪ B := by ext; simp; tauto
  have k : Disjoint ((A \ B) ∪ (B \ A)) (A ∩ B) := by
    apply disjoint_left.mpr
    intro i hi hj
    simp at hi hj
    tauto
  unfold modulus xorSet
  rw [←prod_union_inter,←r,prod_union k,pow_two,mul_assoc]

#print axioms physical_xor
#print axioms completed_xor
#print axioms prime_xor
#print axioms prod_xor
end
end FourSelmer.Pick
