import ITColumn
import ITLocus

/-! Order-free evaluation. All four terms are defined by actual local
tangent products, without reference to tuple order or a chosen basis. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)}

abbrev LabelPair := Finset ℕ × Finset ℕ

def crossValue (U V : ℚ) (I J : Finset ℕ) : Bit :=
  ∑ q ∈ I, observeBit (TestedWY q (modulus J) U V)

def tangentValue (U V : ℚ) (I J : LabelPair) : Bit :=
  observeBit (oneW (modulus I.1) (modulus J.1) U V) +
  observeBit (oneY (modulus I.2) (modulus J.2) U V) +
  (crossValue U V I.1 J.2 + crossValue U V J.1 I.2)

def addresses (t N : ℕ) (m : List ℕ) (d : Frame (n+1)) (x : Space d.a d.b) : LabelPair :=
  (wSupport t N m d.left x.1,ySupport t N m d.right x.2)

lemma eval_parts {a b : ℕ} (B : Form a b) (x y : Space a b) :
    B.val x y = B.val (x.1,0) (y.1,0) + B.val (0,x.2) (0,y.2) +
      (B.val (x.1,0) (0,y.2) + B.val (y.1,0) (0,x.2)) := by
  have e (v : Space a b) : (v.1,0) + ((0,v.2) : Space a b) = v := by simp
  calc
    _ = B.val ((x.1,0) + (0,x.2)) ((y.1,0) + (0,y.2)) := by rw [e,e]
    _ = _ := by
      rw [map_add B.val,LinearMap.add_apply,map_add,map_add,polar B (0,x.2) (y.1,0)]
      rw [add_comm (B.val (y.1,0) (0,x.2)),add_add_add_comm]

variable [(model ν l k p (twist m)).IsElliptic] (z : Scope P Q l k h)
  (old : Place.Old Q l k) (hp : p ∈ P) (hm : m ∈ tuples (n+1) Q)
  (s : RowSize l k p (twist m)) (D : LinkedRow l k p m)
  (g : TangentRow τ σ ν l k p m d)
include z old hp hm s D g

set_option maxHeartbeats 720000 in
theorem TangentRow.cross_value (x : Bits (Fin d.a)) (y : Bits (Fin d.b)) :
    d.B.val (x,0) (0,y) = crossValue (Urow ν l p m) (Vrow ν l k p m)
      (wSupport (width l k p) (affineValue l k p) m d.left x)
      (ySupport (width l k p) (affineValue l k p) m d.right y) := by
  have E := TangentRow.compute z old hp hm s D g
  obtain ⟨f⟩ := g.atlas
  have nd := pairwise_distinct z.pool.basic hm
  rw [E.rectangle nd,crossValue]
  refine sum_congr rfl ?_
  intro q hq
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  have R := Computed.observe_column z old hp hm s f E i y
  rw [wAddress_basis,E.column nd] at R
  apply Eq.symm
  apply observeBit.eq R
  intro b e
  apply TestedWY.eq _ e
  intro a u
  apply Atlas.column_rule z old hp hm s D g.layout f i y a
  rw [mul_add]
  exact u

theorem TangentRow.evaluate (x y : Space d.a d.b) :
    let A := addresses (width l k p) (affineValue l k p) m d
    d.B.val x y = tangentValue (Urow ν l p m) (Vrow ν l k p m) (A x) (A y) := by
  intro A
  have H := TangentRow.every z old hp hm s D g
  have w := observeBit.eq (g.first x.1 y.1).once (fun _ => oneW.eq (H.first x.1 y.1))
  have b := observeBit.eq (g.second x.2 y.2).once (fun _ => oneY.eq (H.second x.2 y.2))
  rw [eval_parts]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) w.symm b.symm)
    (congrArg₂ (· + ·) (TangentRow.cross_value z old hp hm s D g _ _)
      (TangentRow.cross_value z old hp hm s D g _ _))

#print axioms TangentRow.evaluate
end FourSelmer.Pick
