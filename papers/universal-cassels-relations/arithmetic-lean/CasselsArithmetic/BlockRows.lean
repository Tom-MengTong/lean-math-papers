module

public import CasselsArithmetic.BlockLocal

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open LinearMap
variable {I U : Type} [Fintype I] [AddCommGroup U] [Module F U]
    {o : Old I} {n r D : ℕ} {L : Tail n I} {q : Site n I → ℕ}
    {a : Vec r →ₗ[F] Vec n} {A : Flag U} {B : Rows A I}
    {S : U →ₗ[F] Blocks n r}

def kcol (L : Tail n I) (i : Fin n) := embed L (0,unitVec i)
def hcol (L : Tail n I) (a : Vec r →ₗ[F] Vec n) (j : Fin r) := embed L (a (unitVec j),0)

/-- Uncalibrated arithmetic input on even selections. b and c count
the two orientations at N-primes. Only b+c is prescribed. -/
def EvenRead (o : Old I) (L : Tail n I) (q : Site n I → ℕ)
    (m : I → F) (R : Upper n) : Prop :=
  ∃ (w b c : I → F) (d l d' : Column n I) (e : ℕ → F) (t : F),
    b+c = m ∧ Tests o (bar o) m e t ∧
    ∀ (j : Fin n) (i : Fin j.val),
      let x := kcol L (i.castLT (i.isLt.trans j.isLt))
      let y := kcol L j
      R ⟨j,i⟩ = total o q w b c d l (e ∘ q) d' (kernel o q x) (kernel o q y) +
        t * outer (eps ∘ q) x y

/-- Evaluation on J. The lower left Frobenius bit is zero, and the
two diagonal bits read the same character. -/
def onJ {J : Type} [Fintype J] (o : Old I) (q : J → ℕ)
    (w b : I → F) (l : ℕ → F) (t : F) (x y : Label J I) :=
  total o q w b b (character o q b) (l ∘ q) 0 (character o q b) x y +
    t * outer (eps ∘ q) x.primary y.primary

/-- One set of labels for both restrictions. There are no conditions
on the secondary coordinates of the lifts. -/
def JRead (o : Old I) (L : Tail n I) (q : Site n I → ℕ)
    (a : Vec r →ₗ[F] Vec n) (B : Rows A I) (S : U →ₗ[F] Blocks n r) : Prop :=
  ∃ Y : Fin r → Label (Site n I) I, (∀ j, (Y j).primary = hcol L a j) ∧
    ∀ u : A.J, ∃ (w : I → F) (l : ℕ → F) (t : F),
      (∀ i j, (S u.val).2.1 (i,j) =
        onJ o q w (B.h u) l t (kernel o q (kcol L i)) (Y j)) ∧
      (∀ (j : Fin r) (i : Fin j.val), (S u.val).2.2 ⟨j,i⟩ =
        onJ o q w (B.h u) l t (Y (i.castLT (i.isLt.trans j.isLt))) (Y j)) ∧
      (∀ u₀ : A.J₀, u₀.val = u.val → w = B.w u₀ ∧ Tests o (v o) w l t)

def LocalRead (o : Old I) (L : Tail n I) (q : Site n I → ℕ)
    (a : Vec r →ₗ[F] Vec n) (B : Rows A I) (S : U →ₗ[F] Blocks n r) : Prop :=
  (∀ u : ker B.parity, EvenRead o L q (B.m u) (S u.val).1) ∧
  JRead o L q a B S

theorem KK (al : Aligned o L q D) {m : I → F} {R : Upper n}
    (e : EvenRead o L q m R) :
    R = ∑ p, m p • primeKK o L q p := by
  obtain ⟨w,b,c,d,l,d',f,t,h,test,g⟩ := e
  funext ⟨j,i⟩
  rw [g,KK_local,h,kcol,kcol,calibrate al test (sign_K al _ _)]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem KH (e : LocalRead o L q a B S) (u : A.J) :
    (S u.val).2.1 = ∑ p, B.h u p • primeKH o L q a p := by
  obtain ⟨Y,m,h⟩ := e.2
  obtain ⟨w,l,t,g,_⟩ := h u
  funext ⟨i,j⟩
  rw [g,onJ,KH_local,m]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact mixed_sum (o := o) (q := q) (B.h u) (kcol L i) (hcol L a j)

theorem HH (al : Aligned o L q D) (e : LocalRead o L q a B S) (u : A.J₀) :
    (S u.val).2.2 = ∑ p, B.w u p • primeHH o L q a p := by
  obtain ⟨Y,m,h⟩ := e.2
  let u' : A.J := ⟨u.val,A.first u.property⟩
  have z : B.h u' = 0 := (B.hker u').mpr u.property
  obtain ⟨w,l,t,_,g,test⟩ := h u'
  obtain ⟨rfl',c⟩ := test u rfl
  funext ⟨j,i⟩
  change (S u'.val).2.2 ⟨j,i⟩ = _
  rw [g,z,onJ,HH_local,m,m,hcol,hcol,calibrate al c (sign_H al _ _),rfl']
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

end Blocks42
end
end CasselsRelations.Arith
