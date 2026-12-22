import ULAway
import ULRamValue
import EVRead

/-! Equality for arbitrary local points and arbitrary rational
tangents on the first face. The diagonal face stays fixed. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace
noncomputable section
namespace FourSelmer.Place.Constancy
variable {A h n : ℕ} {J Q : Finset ℕ} {m : List ℕ} {D R : ℚ} {a c : Point A}
    (H : Pool8 h Q) (hm : m ∈ tuples n Q) (hA : A ∈ m.toFinset) (hj : J ⊆ m.toFinset)
include H hm hA hj

lemma constant_product (ha : a.N = D) (hc : c.N = D) (hd : Has (modulus J) D) :
    a.product choices (modulus J) = c.product choices (modulus J) := by
  have e : modulus {A} = A := by simp [modulus]
  have k : ∀ (x y : Point (modulus {A})), x.N = D → y.N = D →
      x.product choices (modulus J) = y.product choices (modulus J) :=
    fun x y i j => Recip.independent H hm (singleton_subset_iff.mpr hA) hj x y
      (select _ D) (i.trans hd.spec.symm) (j.trans hd.spec.symm) choices choices
  rw [e] at k
  exact k a c ha hc

variable [f : Fact A.Prime] (g : MixedData A J D R)
include g
lemma ram_bit (ha : a.N = D) (hc : c.N = D) (s : MSite a R A) (w : MSite c R A) :
    s.symbol (modulus J) = w.symbol (modulus J) := by
  have h := Recip.allowed H hm hj
  have hb : (modulus J:ℚ_[A]) ≠ 0 := Nat.cast_ne_zero.mpr h.nz
  by_cases sq : IsSquare (modulus J:ℚ_[A])
  · exact (s.trivial hb sq).trans (w.trivial hb sq).symm
  have hp : A ≠ 2 := by have := H.eight _ (from_tuple hm hA); omega
  have e : modulus {A} = A := by simp [modulus]
  have hs : IsSquare ((A:ℚ_[A])*modulus J) := by
    have k := Recip.nonsplit hp H hm (singleton_subset_iff.mpr hA) hj
    rw [e] at k
    exact k (fun t => not_square (kills t)) (fun t => sq (kills t))
  refine overlap s w (ha.trans hc.symm) hp hb hs (minus h) (has_H g.second hb)
    (by rw [ha]; exact g.ram) (by rw [ha]; exact g.ram') ?_
  rw [norm_div,←(g.levels _ hp sq).1,←norm_div]
  exact g.ram

theorem all_mixed {v : ℂ} (ha : a.N = D) (hc : c.N = D)
    (av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (MSite a R p))
    (r : MSite.Reads c R (modulus J) v) :
    MixedTangents a R (modulus J) v := by
  refine ⟨av,?_⟩
  intro F _ hn hf
  obtain ⟨G,_,hn',hg,rfl⟩ := r
  have h := Recip.allowed H hm hj
  rw [decompose g h hc G hn' hg,decompose g h ha F hn hf,
    Point.product_mul _ _ _ h.nz,Point.product_mul _ _ _ h.nz,
    constant_product H hm hA hj hc ha g.first]
  obtain ⟨s,i⟩ := hf A
  obtain ⟨w,j⟩ := hg A
  rw [←i,←j,ram_bit H hm hA hj g ha hc s w]

#print axioms ram_bit
#print axioms all_mixed
end FourSelmer.Place.Constancy
