import PolarChoice
import AvoidDen

/-! A finite moving symbol, using the prescribed roots and any
q-integral primitive representative. Its definition contains no
column character. Evaluation at the short triple then recovers the
entire correction, including the case U=p. -/
open Finset FourSelmer.Replace FourSelmer.Short FourSelmer.Short.Polar
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {A U q t : ℕ} {a : Local A U} (d : Local A U) {δ : ZMod q}

/-- The second branch just extends the table outside its required domain. -/
def value (δ : ZMod q) :=
  if h : ∃ x : Reduced d, ¬ q ∣ x.z then readNorm h.choose d δ else 1

lemma value_bound (δ : ZMod q) : ‖value d δ‖ ≤ 1 := by
  unfold value
  split
  · exact readNorm_bound _ _ _
  · simp

variable [Fact q.Prime]
theorem value_eq (f : Test q A U δ) (hd : δ ≠ 0)
    (x : Reduced a) (hx : ¬ q ∣ x.z) :
    value d δ = readNorm x d δ := by
  have hn : (A:ZMod q) ≠ 0 := f.root ▸ pow_ne_zero _ hd
  have h := d.avoid f.two hn
  rw [value,dite_eq_left h]
  exact readNorm_eq _ x d f h.choose_spec hx

lemma value_square (f : Test q A U δ) (hd : δ ≠ 0) :
    value d δ * value d δ = 1 := by
  have hn : (A:ZMod q) ≠ 0 := f.root ▸ pow_ne_zero _ hd
  obtain ⟨x,hx⟩ := d.avoid f.two hn
  rw [value_eq d f hd x hx]
  exact readNorm_product x x d f hx hx

lemma value_mask (f : Test q A U δ) (hd : δ ≠ 0)
    (b : Factors U t) (x : Reduced a) (hx : ¬ q ∣ x.z) :
    value d δ = numerator q δ (x.x,x.y) * jac q (b.fac (actualBit d b x)) :=
  (value_eq d f hd x hx).trans (by_mask x d δ b)

lemma value_corrected (f : Test q A U δ) (hd : δ ≠ 0)
    (b : Factors U t) (e : Bits (Fin t)) (x : Primitive (b.signed d e))
    (hx : ¬ q ∣ x.z) :
    walsh e (b.col q) * value d δ =
      jac q (b.fac (e+actualBit d b x.toReduced)) * numerator q δ (x.x,x.y) := by
  have hu := mt (CharP.cast_eq_zero_iff (ZMod q) q U).mpr f.unit
  have hc := ((Fact.out : Nat.Prime q).coprime_iff_not_dvd.mpr hu).symm
  exact corrected_sign hc b e _ (value_mask d f hd b x.toReduced hx)

omit [Fact q.Prime] in
lemma prime_mark (x : Primitive d) (hp : U.Prime) (hA : 2*A ≤ U^2) :
    mark x.toReduced d = 1 := by
  have ht : x.g < U := (Nat.pow_lt_pow_iff_left (n:=2) (by decide)).mp (x.gb.trans_le hA)
  have hs : markedSet x.toReduced d = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p h
    obtain ⟨hp',he⟩ := mem_filter.mp h
    have pd := Nat.dvd_of_mem_primeFactors hp'
    have pe := ((Nat.dvd_prime hp).mp pd).resolve_left (Nat.prime_of_mem_primeFactors hp').ne_one
    subst p
    have hb := x.branch U hp' (fun h => ht.not_ge (Nat.le_of_dvd x.gp h))
    have hv := mt (x.toReduced.branches hp' (d.hr _ hp')).mp (not_not.mpr hb)
    rw [Polar.index,ite_eq_right hv] at he
    exact zero_ne_one he
  rw [mark,hs,prod_empty]

lemma value_prime (f : Test q A U δ) (hd : δ ≠ 0)
    (x : Primitive d) (hp : U.Prime) (hA : 2*A ≤ U^2) (hx : ¬ q ∣ x.z) :
    value d δ = numerator q δ (x.x,x.y) := by
  rw [value_eq d f hd x.toReduced hx,readNorm,prime_mark d x hp hA,jac_one,mul_one]
  rfl

#print axioms value_eq
#print axioms value_corrected
#print axioms value_prime
end
end FourSelmer.NormGrid
