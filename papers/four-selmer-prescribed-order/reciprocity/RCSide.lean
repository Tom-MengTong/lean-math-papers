import RCForm
import TangentRead

/-! Both norm conics for each admissible label. The data allow
the empty support and either orientation of the scale. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace
noncomputable section
namespace FourSelmer.Place.Recip
variable {h n U : ℕ} {Q I J : Finset ℕ} {m : List ℕ} {u v w δ : ℚ}

structure Both (m : List ℕ) (I : Finset ℕ) (u v : ℚ) : Prop where
  sub : I ⊆ m.toFinset
  first : Has (modulus I) u
  second : Has (modulus I) v
  ram : ∀ a : Point (modulus I), a.N = u ∨ a.N = v → RamUnits a

structure Source (h : ℕ) (m : List ℕ) (I : Finset ℕ) (v w : ℚ) (U : ℕ) : Prop where
  sub : I ⊆ m.toFinset
  data : I.Nonempty → Ready h I U ∧ Safe I v ∧ Safe I w

lemma Source.both (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (s : Source h m I v w U)
    (hd : δ = 2*twist m ∨ δ = -(2*twist m)) (hu : δ*v ≠ 0) (hv : δ*(w*U) ≠ 0) :
    Both m I (δ*v) (δ*(w*U)) := by
  rcases I.eq_empty_or_nonempty with rfl|hn
  · refine ⟨s.sub,has_empty hu,has_empty hv,?_⟩
    intro a _ p _ e
    simp [modulus,(Fact.out : p.Prime).ne_one] at e
  obtain ⟨g,hv',hw⟩ := s.data hn
  have F := hw.mul (safe_moving g choices H)
  have hs := common H hm s.sub hn
  have hd' : Has (modulus I) δ := hd.elim (fun he => he.symm ▸ hs.1) (fun he => he.symm ▸ hs.2)
  refine ⟨s.sub,hd'.mul hv'.has,hd'.mul F.has,?_⟩
  have aux {a : Point (modulus I)} {t : ℚ} (e : a.N = δ*t) (f : Safe I t) : RamUnits a := by
    apply pool_ram H hm s.sub _ f.units
    rcases hd with h'|h'
    · left; rw [e,h']
    · right; rw [e,h',neg_mul]
  exact fun _ h => h.elim (fun e => aux e hv') (fun e => aux e F)

lemma Both.has (s : Both m I u v) : Has (modulus I) (u*v) := s.first.mul s.second

theorem Both.evaluate (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (s : Both m I u v) (t : Both m J u v)
    {a c : Point (modulus I)} (ha : a.N = u) (hc : c.N = v) (b : Choices) :
    sgn (value (u*v) I J) = a.product b (modulus J) * c.product b (modulus J) := by
  have e := allowed H hm t.sub
  rw [value_sign _ _ e,←Point.product_mul _ _ _ e.nz]
  exact independent H hm s.sub t.sub _ _ (select _ (u*v)) (s.has.spec.trans t.has.spec.symm)
    ((Point.N_mul a c).trans (by rw [ha,hc,t.has.spec])) _ _

theorem Source.read (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (s : Source h m I v w U) (hn : I.Nonempty)
    (f : Both m I (δ*v) (δ*(w*U))) (t : Both m J (δ*v) (δ*(w*U)))
    (hd : δ = 2*twist m ∨ δ = -(2*twist m)) :
    sgn (value (δ*v*(δ*(w*U))) I J) =
      ∏ q ∈ J, moving H choices I U q * sgn (fixedMark choices v w I q) := by
  obtain ⟨g,hv,hw⟩ := s.data hn
  have hs := common H hm s.sub hn
  have hd' : Has (modulus I) δ := hd.elim (fun he => he.symm ▸ hs.1) (fun he => he.symm ▸ hs.2)
  let a := select (modulus I) δ
  let x := select (modulus I) v
  let y := select (modulus I) w
  let z := Point.reduced (pick H choices g)
  have ha : (a.mul x).N = δ*v := by rw [Point.N_mul,hd'.spec,hv.has.spec]
  have hc : (a.mul (y.mul z)).N = δ*(w*U) := by
    rw [Point.N_mul,hd'.spec,Point.N_mul,hw.has.spec,Point.reduced_N]
  have hu := (allowed H hm t.sub).nz
  have hj : ∀ q ∈ J, q ≠ 0 := fun q hq => ((H.in_tuple hm) _ (t.sub hq)).1.ne_zero
  rw [Both.evaluate H hm f t ha hc choices,Point.product_mul _ _ _ hu,
    Point.product_mul a _ _ hu,mul_mul_mul_comm,a.product_square _ hu,one_mul,
    Point.product_mul _ _ _ hu,Point.product_all _ _ hj,Point.product_all _ _ hj,
    Point.product_all _ _ hj,←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun q hq => ?_
  rw [fixedMark_eq choices v w I (hj q hq),Point.moving_product H choices g]
  exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)

#print axioms Both.evaluate
#print axioms Source.read
end FourSelmer.Place.Recip
