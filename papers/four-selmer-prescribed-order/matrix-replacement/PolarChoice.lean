import PolarJac

/-! Independence of the finite formula from the short triple. No
choice of a common denominator avoiding every moving prime is needed. -/
open Finset FourSelmer.Replace FourSelmer.Short FourSelmer.Short.Polar
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {A U q t : ℕ} {d d' : Local A U} (x : Reduced d) (y : Reduced d')
  (d₀ : Local A U) {δ : ZMod q}

def readNorm (δ : ZMod q) :=
  chi q (plus x δ) * jac q (mark x d₀)

lemma readNorm_bound (δ : ZMod q) : ‖readNorm x d₀ δ‖ ≤ 1 :=
  unit_mul (symbol_bound _ _) (jac_le _ _)

variable [Fact q.Prime]
lemma readNorm_product (f : Test q A U δ) (hx : ¬q ∣ x.z) (hy : ¬q ∣ y.z) :
    readNorm x d₀ δ * readNorm y d₀ δ = 1 := by
  obtain ⟨s,t,hs,hl,ht,h⟩ := Polar.compare x y f.root f.two f.unit
    (mt (CharP.cast_eq_zero_iff (ZMod q) q _).mp hx)
    (mt (CharP.cast_eq_zero_iff (ZMod q) q _).mp hy)
  have h2 : chi q 2 = 1 := by
    have e := f.split 2 Nat.prime_two (dvd_mul_right 2 A)
    simpa only [Nat.cast_ofNat] using (chi_nat (q:=q) 2).trans e
  have H := congrArg (chi q) h
  rw [chi_prod,chi_prod,chi_prod,h2,one_mul,chi_prod,sq,chi_prod,chi_sq ht,mul_one] at H
  have he : chi q (plus x δ)*chi q (plus y δ) = chi q (L x y s:ZMod q)*chi q (U:ZMod q) := by
    rw [←H,←mul_assoc,←mul_assoc,chi_sq hl,one_mul]
  unfold readNorm
  calc
    _ = (chi q (plus x δ)*chi q (plus y δ))*jac q (mark x d₀)*jac q (mark y d₀) := by ring
    _ = _ := by rw [he]; exact jac_polar x y d₀ f hs hl

theorem readNorm_eq (f : Test q A U δ) (hx : ¬q ∣ x.z) (hy : ¬q ∣ y.z) :
    readNorm x d₀ δ = readNorm y d₀ δ := by
  calc
    _ = readNorm x d₀ δ * (readNorm y d₀ δ * readNorm y d₀ δ) :=
      by rw [readNorm_product y y d₀ f hy hy,mul_one]
    _ = _ := by rw [←mul_assoc,readNorm_product x y d₀ f hx hy,one_mul]

theorem mask_mark (f : Factors U t) : f.fac (actualBit d₀ f x) = mark x d₀ := by
  have eq : f.part (actualBit d₀ f x) = markedSet x d₀ := by
    ext p
    by_cases hp : p ∈ U.primeFactors
    · have h := hp
      rw [← f.full] at h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [f.negative,markedSet,mem_filter,and_iff_right hp]
      simp only [actualBit,index]
      split <;> simp
    · exact iff_of_false (fun h => hp (f.sub _ h)) (fun h => hp (mem_filter.mp h).1)
  rw [Factors.fac,eq]
  rfl

omit [Fact q.Prime] in
lemma by_mask (δ : ZMod q) (f : Factors U t) :
    readNorm x d₀ δ = numerator q δ (x.x,x.y) * jac q (f.fac (actualBit d₀ f x)) := by
  rw [mask_mark]
  rfl

#print axioms readNorm_eq
#print axioms by_mask
end
end FourSelmer.NormGrid
