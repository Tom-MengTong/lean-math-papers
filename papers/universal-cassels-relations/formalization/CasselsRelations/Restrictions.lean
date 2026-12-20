module

public import CasselsRelations.Stable

@[expose] public section

/-! Pull back the three expressions of Proposition 3.2 directly from
the prime readings. Both orders of the Legendre symbol are retained.
The arithmetic assertion that the expressions compute the pairing is
a separate premise. -/
namespace CasselsRelations.Frame
open Primes Classical Module LinearMap
noncomputable section
variable {I : Type} [Fintype I] {n r : ℕ} {o : Old I} {L : Tail n I}

def bits (o : Old I) (p : I) := eps (o.p p)
def vRow (o : Old I) (q : Site n I → ℕ) (p : I) : Column n I :=
  fun j => nb (o.p p) (q j)
def barRow (o : Old I) (q : Site n I → ℕ) (p : I) : Column n I :=
  fun j => nb (q j) (o.p p)

/-- The value on x,y of diag(u) + u vᵗ. -/
def term (u v x y : Column n I) : F := dot u (x*y) + dot u x * dot v y

theorem w_sum (z : Column n I) (p : I) :
    dot (wSite p) z = ∑ i, z (.inr (p,i)) := by
  rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [wSite,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,
    ite_mul,one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem e_sum (z : Column n I) :
    dot eSite z = (∑ i, z (.inl (.inl i))) + ∑ i, z (.inl (.inr i)) := by
  simp [dot,Fintype.sum_sum_type,eSite]

theorem w_embed (p : I) (x : Pair n) : dot (wSite p) (embed L x) = wEval L p x := by
  rw [w_sum]
  change (∑ i, ((0 : Added n I → F) + L x) (p,i)) = _
  rw [zero_add]
  rfl

theorem e_embed (x : Pair n) : dot eSite (embed L x) = epsEval x := by
  rw [e_sum]
  simp only [epsEval,mass,Pi.add_apply,Finset.sum_add_distrib]
  rfl

theorem w_product (p : I) (x y : Pair n) :
    dot (wSite p) (embed L x * embed L y) = dot (slice L p x) (slice L p y) := by
  rw [w_sum]
  change (∑ i, ((0 : Added n I → F) + L x) (p,i) *
    ((0 : Added n I → F) + L y) (p,i)) = _
  rw [zero_add,zero_add]
  rfl

theorem e_product (x y : Pair n) :
    dot eSite (embed L x * embed L y) = diagOld x y := by
  rw [e_sum]
  rfl

theorem v_sum (s : Seed o (request o L)) (p : I) (z : Column n I) :
    dot (vRow o s.q p) z = dot (wSite p) z + bits o p * dot eSite z := by
  have eq (j) : vRow o s.q p j = wSite p j + bits o p * eSite j :=
    s.pos.old j (Finset.mem_univ _) p
  simp only [dot,eq,add_mul,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]

theorem bar_eq (s : Seed o (request o L)) (p : I) : barRow o s.q p = wSite p :=
  funext (actual_bar s p)

def primeKK (o : Old I) (L : Tail n I) (q : Site n I → ℕ) (p : I) : Upper n :=
  fun ⟨j,i⟩ => term (barRow o q p) (barRow o q p)
    (embed L (0,unitVec (i.castLT (i.isLt.trans j.isLt)))) (embed L (0,unitVec j))

def primeKH (o : Old I) (L : Tail n I) (q : Site n I → ℕ)
    (a : Vec r →ₗ[F] Vec n) (p : I) : Rectangle n r :=
  fun ⟨i,j⟩ => term (barRow o q p) (vRow o q p)
    (embed L (0,unitVec i)) (embed L (a (unitVec j),0))

def primeHH (o : Old I) (L : Tail n I) (q : Site n I → ℕ)
    (a : Vec r →ₗ[F] Vec n) (p : I) : Upper r :=
  fun ⟨j,i⟩ => term (vRow o q p) (vRow o q p)
    (embed L (a (unitVec (i.castLT (i.isLt.trans j.isLt))),0)) (embed L (a (unitVec j),0))

theorem read_KK (s : Seed o (request o L)) : primeKK o L s.q = kk L := by
  funext p ⟨j,i⟩
  simp only [primeKK,term,bar_eq s,w_product,w_embed,kk,pullG,vEval,zero_mul,add_zero]

theorem read_KH (s : Seed o (request o L)) (a : Vec r →ₗ[F] Vec n) :
    primeKH o L s.q a = kh a L (bits o) := by
  funext p ⟨i,j⟩
  simp only [primeKH,term,bar_eq s,v_sum s,w_product,w_embed,e_embed,kh,vEval]

theorem read_HH (s : Seed o (request o L)) (a : Vec r →ₗ[F] Vec n) :
    primeHH o L s.q a = hh a L (bits o) := by
  funext p ⟨j,i⟩
  simp only [primeHH,term,v_sum s,w_product,e_product,w_embed,e_embed,hh,pullG,vEval]

end
end CasselsRelations.Frame
