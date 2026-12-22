import RCTable
import CVLabels

/-! Recover the rectangular term for arbitrary completed masks, including
overlapping axes. This is purely linear, before evaluating any symbols. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
namespace FourSelmer.Pick
variable {n p : ℕ} {m : List ℕ} {ν : Bool} {l k : ℤ} {d : Frame (n+1)}

lemma xor_bits (v : ℕ → Bit) (A B : Finset ℕ) :
    ∑ i ∈ xorSet A B, v i = (∑ i ∈ A, v i) + (∑ i ∈ B, v i) := by
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun i ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have hm : A \ B = A \ (A ∩ B) := by ext i; simp only [mem_sdiff,mem_inter]; tauto
  have hn : B \ A = B \ (A ∩ B) := by ext i; simp only [mem_sdiff,mem_inter]; tauto
  rw [xorSet,sum_union hd,hm,hn,sum_sdiff_eq_sub inter_subset_left,
    sum_sdiff_eq_sub inter_subset_right,sub_add_sub_comm,twice,sub_zero]

lemma mix_xor (a : ℕ) (I J : Finset ℕ) (r : ℕ) :
    mixTable ν l k m a (xorSet I J) r =
    mixTable ν l k m a I r + mixTable ν l k m a J r := by
  by_cases ha : a.Prime
  · let _ : Fact a.Prime := ⟨ha⟩
    simp only [mixTable,dite_eq_left ha,Place.code_sum,xor_bits]
  · simp [mixTable,ha]

lemma check_bits {b : ℕ} (r s : Bits (Fin b) → Bit)
    (hr : ∀ x y, r (x+y) = r x + r y) (hs : ∀ x y, s (x+y) = s x + s y)
    (hb : ∀ i, r (Pi.basisFun Bit _ i) = s (Pi.basisFun Bit _ i)) :
    ∀ x, r x = s x := by
  let f := AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' r hr)
  let g := AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' s hs)
  have e : f = g := (Pi.basisFun Bit _).ext hb
  exact fun x => LinearMap.congr_fun e x

lemma Computed.column (nd : m.Nodup) (E : Computed ν l k p m d) (i : Fin d.a) :
    ∀ y : Bits (Fin d.b), d.B.val (Pi.basisFun Bit _ i,0) (0,y) =
      let t := width l k p
      let N := affineValue l k p
      let q := point t N m (d.left i)
      mixTable ν l k m q (ySupport t N m d.right y) (p%q) := by
  have a := E.aligned
  apply check_bits _ _ _ _ (E.cross i)
  · intro x y
    rw [←map_add,Prod.mk_add_mk,zero_add]
  intro x y
  dsimp only [ySupport]
  rw [physical_xor,completed_xor (a.y_sub x) (a.y_sub y),
    prime_xor nd ((completed_ok (a.y_sub x)).1.trans (filter_subset _ _))
      ((completed_ok (a.y_sub y)).1.trans (filter_subset _ _)),mix_xor]

lemma Computed.rectangle (nd : m.Nodup) (E : Computed ν l k p m d)
    (y : Bits (Fin d.b)) :
    ∀ x : Bits (Fin d.a), d.B.val (x,0) (0,y) =
      let t := width l k p
      let N := affineValue l k p
      ∑ q ∈ wSupport t N m d.left x,
        mixTable ν l k m q (ySupport t N m d.right y) (p%q) := by
  have a := E.aligned
  apply check_bits
  · intro x v
    rw [←LinearMap.add_apply,←map_add,Prod.mk_add_mk,add_zero]
  · intro x v
    dsimp only [wSupport]
    rw [physical_xor,prime_xor nd ((a.w_sub x).trans (filter_subset _ _))
      ((a.w_sub v).trans (filter_subset _ _)),xor_bits]
  intro i
  dsimp only
  rw [basic_W,sum_singleton]
  exact E.column nd i y

#print axioms Computed.column
#print axioms Computed.rectangle
end FourSelmer.Pick
