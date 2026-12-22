import FixedNorm

/-! Both internal identities from a single Cassels rule, for any source
and any composite target in the tuple (including overlap). -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {n h U : ℕ} {m : List ℕ} {I J Q : Finset ℕ} {v w δ : ℚ} {sign : ℂ}

def PairRule (A q : ℕ) (u v : ℚ) (sign : ℂ) : Prop :=
  ∀ a c : Point A, a.N = u → c.N = v → Tangents a c q sign

def fixedMark (b : Choices) (v w : ℚ) (I : Finset ℕ) (q : ℕ) :=
  bitOf ((select (modulus I) v).product b q * (select (modulus I) w).product b q)

lemma fixedMark_eq (b : Choices) (v w : ℚ) (I : Finset ℕ) {q : ℕ} (hq : q ≠ 0) :
    sgn (fixedMark b v w I q) =
      (select (modulus I) v).product b q * (select (modulus I) w).product b q := by
  apply of_square
  rw [mul_mul_mul_comm,Point.product_square _ _ hq,Point.product_square _ _ hq,one_mul]

lemma safe_moving (g : Ready h I U) (b : Choices) (H : Pool8 h Q) :
    Safe I U := by
  refine ⟨⟨_,Point.reduced_N (pick H b g)⟩,fun p hp inst => ?_⟩
  rw [Rat.cast_natCast,Padic.norm_natCast_eq_one_iff]
  exact (coprime_of_one inst.out (g.2.2.conditions.onSource p hp)).symm

theorem internal_read (H : Pool8 h Q) (hm : m ∈ tuples n Q) (hi : I ⊆ m.toFinset)
    (hj : J ⊆ m.toFinset) (g : Ready h I U) (b : Choices)
    (hv : Safe I v) (hw : Safe I w) (hd : δ = 2*twist m ∨ δ = -(2*twist m))
    (R : PairRule (modulus I) (modulus J) (δ*v) (δ*(w*U)) sign) :
    sign = ∏ q ∈ J, moving H b I U q * sgn (fixedMark b v w I q) := by
  let A := modulus I
  have hs := common H hm hi g.1
  have hd' : Has A δ := hd.elim (fun he => he.symm ▸ hs.1) (fun he => he.symm ▸ hs.2)
  let a := select A δ
  let x := select A v
  let y := select A w
  let z := Point.reduced (pick H b g)
  have ha : (a.mul x).N = δ*v := by rw [Point.N_mul,hd'.spec,hv.has.spec]
  have hc : (a.mul (y.mul z)).N = δ*(w*U) := by
    rw [Point.N_mul,hd'.spec,Point.N_mul,hw.has.spec,Point.reduced_N]
  have units {d : Point (modulus I)} {t : ℚ} (e : d.N = δ*t) (f : Safe I t) :
      RamUnits d := by
    apply pool_ram H hm hi _ f.units
    rcases hd with h'|h'
    · left; rw [e,h']
    · right; rw [e,h',neg_mul]
  have t := pool_target H hm hi hj
  have hu : modulus J ≠ 0 := by have := t.eight; omega
  have hj' : ∀ q ∈ J, q ≠ 0 := fun q hq => ((H.in_tuple hm) _ (hj hq)).1.ne_zero
  have eq := (R _ _ ha hc).cancel b t (units ha hv) (units hc (hw.mul (safe_moving g b H)))
  rw [eq,Point.product_mul _ _ _ hu,Point.product_all _ _ hj',Point.product_all _ _ hj',
    Point.product_all _ _ hj',←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun q hq => ?_
  rw [fixedMark_eq b v w I (hj' q hq),Point.moving_product H b g]
  exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)

#print axioms internal_read
end
end FourSelmer.Place
