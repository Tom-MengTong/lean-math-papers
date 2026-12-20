module

public import CasselsRelations.Quartets
public import CasselsRelations.Sites

@[expose] public section
/-! Actual Legendre readings on the representatives used on both sides
of the isogeny. A lift of a squareclass may carry the factor five.
We keep that factor until the four evaluations are summed. -/
namespace CasselsRelations.Primes
open Finset Classical Module
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

def reading (l : ℕ) (z : ℤ) : F := if IsSquare (z : ZMod l) then 0 else 1

theorem reading_nat (l x : ℕ) : reading l x = nb l x := by
  simp [reading,nb]

theorem reading_sign {l N b : ℕ} (f : Fresh N b l) (a : F) (z : ℤ) :
    reading l (sign a * z) = reading l z := by
  have sq := (eps_neg f.1).mp f.epsilon
  rcases binary a with rfl|rfl
  · simp [sign]
  have iff : IsSquare ((-1 : ZMod l) * (z : ZMod l)) ↔ IsSquare (z : ZMod l) := by
    refine ⟨fun h => ?_,sq.mul⟩
    simpa using sq.mul h
  simp only [reading,sign,one_ne_zero,ite_false,Int.cast_mul,Int.cast_neg,Int.cast_one,iff]

def mag (q : J → ℕ) (c : F) (v : J → F) : ℕ :=
  (if c = 0 then 1 else 5) * ∏ j, if v j = 0 then 1 else q j

def scalar (q : J → ℕ) (a c : F) (v : J → F) : ℤ := sign a * mag q c v

def test (q : J → ℕ) (l : ℕ) (v : J → F) : F := ∑ j, v j * nb l (q j)

omit [Fintype J] in
theorem nb_prod {l : ℕ} (pr : l.Prime) (q : J → ℕ)
    (co : ∀ i, l.Coprime (q i)) (v : J → F) (S : Finset J) :
    nb l (∏ j ∈ S, if v j = 0 then 1 else q j) = ∑ j ∈ S, v j * nb l (q j) := by
  induction S using Finset.induction_on with
  | empty => simp [nb_zero]
  | @insert i S hi ih =>
    have u (j : J) : l.Coprime (if v j = 0 then 1 else q j) := by
      split
      · exact Nat.coprime_one_right _
      · exact co j
    rw [prod_insert hi,sum_insert hi, nb_mul pr (u i)
      (Nat.Coprime.prod_right (fun j _ => u j)),ih]
    rcases binary (v i) with e|e
    · simp [e,nb_zero]
    · simp [e]

theorem test_dual (f : Dual F (J → F)) (q : J → ℕ) (l : ℕ)
    (h : ∀ i, nb l (q i) = f (Pi.single i 1)) (v : J → F) : test q l v = f v := by
  have eq := congrArg f ((Pi.basisFun F J).sum_repr v)
  simpa only [test,h,map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul] using eq

variable {o : Old I} {t : Request I J} (s : Seed o t) {l b : ℕ}

theorem Seed.mag_unit (f : Fresh s.N b l) (c : F) (v : J → F) :
    l.Coprime (mag s.q c v) := by
  have cop := f.cop s.positive
  unfold mag
  apply Nat.Coprime.mul_right
  · split
    · exact Nat.coprime_one_right _
    · exact cop.of_dvd_right (dvd_trans (by decide : 5 ∣ 40) s.forty)
  · apply Nat.Coprime.prod_right
    intro i _
    split
    · exact Nat.coprime_one_right _
    · exact cop.of_dvd_right (s.q_dvd i)

theorem Seed.scalar_read (f : Fresh s.N b l) (a c : F) (v : J → F) :
    reading l (scalar s.q a c v) = c + test s.q l v := by
  rw [scalar,reading_sign f,reading_nat]
  have unit := Nat.coprime_mul_iff_right.mp (s.mag_unit f c v)
  have co (i) := (f.cop s.positive).of_dvd_right (s.q_dvd i)
  rw [mag,nb_mul f.1 unit.1 unit.2,nb_prod f.1 s.q co]
  rcases binary c with rfl|rfl <;> simp [test,nb_zero,f.inert s.high]

/-- On this subgroup, equal squareclasses modulo five imply equal split
coordinates. Varying the inert evaluation first detects the total factor
of five, then each split coordinate. -/
theorem Seed.separate {a c a' c' : F} {x y : J → F}
    (h : IsSquare ((scalar s.q a c x * scalar s.q a' c' y : ℤ) : ℚ)) :
    c = c' ∧ x = y := by
  have eq (l : ℕ) (f : Fresh s.N 0 l) : c + test s.q l x = c' + test s.q l y := by
    have sq := IsSquare.map (Int.castRingHom (ZMod l)) (Rat.isSquare_intCast_iff.mp h)
    have r : reading l (scalar s.q a c x * scalar s.q a' c' y) = 0 := ite_eq_left sq
    have mul : scalar s.q a c x * scalar s.q a' c' y =
        sign a * (sign a' * ((mag s.q c x * mag s.q c' y : ℕ) : ℤ)) := by
      rw [Nat.cast_mul,scalar,scalar]; ring
    rw [mul,reading_sign f,reading_sign f,reading_nat,
      nb_mul f.1 (s.mag_unit f _ _) (s.mag_unit f _ _)] at r
    rw [← s.scalar_read f a c x, ← s.scalar_read f a' c' y,
      scalar,scalar,reading_sign f,reading_sign f,reading_nat,reading_nat]
    exact add_left_cancel ((twice _).trans r.symm)
  obtain ⟨l,fl,zero⟩ := s.fresh_prime 0 0
  have same : c = c' := by simpa [test,zero] using eq l fl
  refine ⟨same,?_⟩
  funext i
  obtain ⟨k,fk,hk⟩ := s.fresh_prime 0 (Pi.single i 1)
  simpa [test,hk,Pi.single_apply,same] using eq k fk

end
end CasselsRelations.Primes
