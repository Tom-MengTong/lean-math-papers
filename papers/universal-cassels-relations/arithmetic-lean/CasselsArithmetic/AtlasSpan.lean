module

public import CasselsArithmetic.AtlasTable

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Atlas
open Primes CasselsRelations.Frame
variable {n r : ℕ} {V : Type} [AddCommGroup V]
    (m : V → V → F) (A : Vec n →+ V) (B : Vec r →+ V)
    (left : ∀ x y z, m (x+y) z = m x z + m y z)
    (symm : ∀ x y, m x y = m y x)
    (alt : ∀ x, m x x = 0)
    (onto : Function.Surjective (A.coprod B))

theorem extend_point (a : Vec n → F) (h : ∀ x y, a (x+y) = a x + a y)
    (k : ∀ i, a (unitVec i) = 0) (x : Vec n) : a x = 0 := by
  have e : (AddMonoidHom.mk' a h).toZModLinearMap 2 = 0 := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact k i
  exact LinearMap.congr_fun e x

include left in
theorem extend_rectangle
    (right : ∀ x y z, m z (x+y) = m z x + m z y)
    (k : ∀ i j, m (A (unitVec i)) (B (unitVec j)) = 0)
    (x : Vec n) (y : Vec r) : m (A x) (B y) = 0 := by
  refine extend_point (fun v => m (A v) (B y)) (fun v w => ?_) (fun i => ?_) x
  · rw [map_add,left]
  exact extend_point (fun v => m (A (unitVec i)) (B v))
    (fun v w => by rw [map_add,right]) (k i) y

include left symm alt in
theorem extend_upper
    (k : ∀ (j : Fin n) (i : Fin j.val),
      m (A (unitVec (i.castLT (i.isLt.trans j.isLt)))) (A (unitVec j)) = 0)
    (x y : Vec n) : m (A x) (A y) = 0 := by
  have right (x y z) : m z (x+y) = m z x + m z y := by
    rw [symm z,left,symm x,symm y]
  refine extend_rectangle m A A left right (fun i j => ?_) x y
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact k j ⟨_,lt⟩
  · exact alt _
  rw [symm]
  exact k i ⟨_,lt⟩

include left symm onto in
theorem extend_blocks
    (p : ∀ x y, m (A x) (A y) = 0)
    (q : ∀ x y, m (A x) (B y) = 0)
    (s : ∀ x y, m (B x) (B y) = 0) : ∀ x y, m x y = 0 := by
  intro x y
  obtain ⟨⟨a,b⟩,rfl⟩ := onto x
  obtain ⟨⟨c,d⟩,rfl⟩ := onto y
  change m (A a+B b) (A c+B d) = 0
  rw [left,symm (A a),symm (B b),left,left,p,q,symm (B d) (A a),q,s]
  simp

end Atlas
end
end CasselsRelations.Arith
