import JointChoice

/-! The ramified target also has a computable sign. In particular an
overlap does not require a new choice of norm solution, or an input bit. -/
open Finset FourSelmer.Replace FourSelmer.Short FourSelmer.Short.Polar FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
open scoped Classical
variable {I Q : Finset ℕ} {U q h : ℕ} {m : List ℕ} (H : Pool8 h Q) (b : Choices)

def bitOf (z : ℂ) : Bit := if z = 1 then 0 else 1

lemma of_square {z : ℂ} (he : z*z = 1) : sgn (bitOf z) = z := by
  rcases sq_eq_one_iff.mp (show z^2 = 1 by rw [sq,he]) with rfl|rfl <;> norm_num [sgn,bitOf]

lemma at_overlap (g : Ready h I U) (hq : q ∈ Q) (hi : q ∈ I) :
    moving H b I U q = jac q (mark (pick H b g) (datum b g)) * jac q (pick H b g).z := by
  have hd : q ∣ modulus I := Nat.dvd_of_mem_primeFactors (by rwa [factors_eq g.2.1])
  rw [moving,dite_eq_left g]
  exact at_ramified _ _ rfl (H.basic _ hq).2.1 (H.basic _ hq).1 (H.two hq) hd

lemma bit_overlap (g : Ready h I U) (hq : q ∈ Q) (hi : q ∈ I) :
    sgn (bitOf (moving H b I U q)) = moving H b I U q := by
  have hp := (H.basic q hq).1
  let : Fact q.Prime := ⟨hp⟩
  have hd : q ∣ modulus I := Nat.dvd_of_mem_primeFactors (by rwa [factors_eq g.2.1])
  have hx : (pick H b g).z.Coprime q :=
    (hp.coprime_iff_not_dvd.mpr (fun h => denom_coprime _ h hd)).symm
  have hc := Nat.Coprime.of_dvd_left (mark_dvd (pick H b g) (datum b g))
    (coprime_of_one hp (g.2.2.conditions.onSource q hi))
  apply of_square
  rw [at_overlap H b g hq hi,mul_mul_mul_comm,jac_sq hc,jac_sq hx,mul_one]

structure Fixed where
  branch : Choices
  w : Finset ℕ → ℕ → Bit
  y : Finset ℕ → ℕ → Bit

def table (H : Pool8 h Q) (s : Fixed) : ReadingTable :=
  ⟨s.branch,s.w,s.y,fun I U q => bitOf (moving H s.branch I U q)⟩

variable {n : ℕ} (s : Fixed)
lemma tuple_effective (g : Ready h I U)
    (hm : m ∈ tuples n Q) (hs : I ⊆ m.toFinset) (hq : q ∈ m) (hi : q ∉ I)
    (hu : jacobiSym (U:ℤ) q = 1) :
    moving H s.branch I U q = reading s.branch h I U q := by
  have hQ := ((mem_tuples _ _ _).mp hm).2.1
  exact effective H s.branch g (fun x hx => hQ x (List.mem_toFinset.mp (hs hx)))
    (hQ _ hq) hi (fun x hx => H.together hm (List.mem_toFinset.mp (hs hx)) hq
      (fun e => hi (e ▸ hx))) hu

lemma W_product (g : Ready h I U) (hm : m ∈ tuples n Q)
    (hs : I ⊆ m.toFinset) (hq : q ∈ m) (hi : q ∉ I) (hu : jacobiSym (U:ℤ) q = 1) :
    (table H s).W h I U q = moving H s.branch I U q * sgn (s.w I q) := by
  rw [tuple_effective H s g hm hs hq hi hu]
  simp [ReadingTable.W,ReadingTable.wSign,table,g.1.ne_empty]

lemma Y_product (g : Ready h I U) (hm : m ∈ tuples n Q)
    (hs : I ⊆ m.toFinset) (hq : q ∈ m) (hu : jacobiSym (U:ℤ) q = 1) :
    (table H s).Y h I U q = moving H s.branch I U q * sgn (s.y I q) := by
  unfold ReadingTable.Y ReadingTable.yRead ReadingTable.ySign
  rw [ite_eq_right g.1.ne_empty]
  by_cases hi : q ∈ I
  · rw [ite_eq_left hi]
    exact congrArg (fun z => z * sgn (s.y I q))
      (bit_overlap H s.branch g (((mem_tuples _ _ _).mp hm).2.1 _ hq) hi)
  · rw [ite_eq_right hi,tuple_effective H s g hm hs hq hi hu]
    rfl

#print axioms at_overlap
#print axioms W_product
#print axioms Y_product
end
end FourSelmer.Place
