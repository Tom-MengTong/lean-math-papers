import XDAxes

/-! The two old square tests suffice to construct the actual labels.
In particular the parity at p is already encoded in a single square test. -/
open Finset FourSelmer.Pick
noncomputable section
namespace FourSelmer.Local
variable {p N D L K r q : ℕ} {U V a b c : ℚ} {m : List ℕ}

lemma EveryTriple.second (t : EveryTriple U V a b c) (hd : D ≠ 0)
    (ha : IsSquare (strip D a)) (hc : IsSquare (strip D c)) :
    IsSquare (strip D b) := by
  have ap := (strip_pos D a).mp (lt_of_le_of_ne ha.nonneg (strip_ne D t.ha).symm)
  have cp := (strip_pos D c).mp (lt_of_le_of_ne hc.nonneg (strip_ne D t.hc).symm)
  have pos : 0 < b :=
    pos_of_mul_pos_right (pos_of_mul_pos_left
      (lt_of_le_of_ne t.norm.nonneg (mul_ne_zero (mul_ne_zero t.ha t.hb) t.hc).symm) cp.le) ap.le
  apply On.at_one _ ((strip_pos D b).mpr pos)
  refine ⟨strip_ne D t.hb,fun q hq _ => ?_⟩
  by_cases e : q ∣ D
  · exact strip_inside t.hb (Nat.mem_primeFactors.mpr ⟨hq,e,hd⟩)
  have i := (Rat.isSquare_iff_even_factorization.mp ha).2 q hq
  have j := (Rat.isSquare_iff_even_factorization.mp hc).2 q hq
  rw [strip_outside t.ha hq e,Int.even_iff] at i
  rw [strip_outside t.hc hq e,Int.even_iff] at j
  rw [strip_outside t.hb hq e]
  let _ : Fact q.Prime := ⟨hq⟩
  have := t.total_at q
  omega

lemma square_ratio {x y : ℚ} (hx : x ≠ 0) (h : IsSquare (x*y)) :
    ∃ z, y = x*z^2 := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z/x,?_⟩
  field_simp
  linear_combination hz

/-- The two remaining global tests, without any claim about their proof. -/
def OldTests (D : ℕ) (a c : ℚ) := IsSquare (strip D a) ∧ IsSquare (strip D c)

structure LabelCertificate (p N D : ℕ) (a b c : ℚ) : Prop where
  allowed : admissibleLabel p N D (cut D c,cut D b)
  squareA : ∃ u : ℚ, (modulus (cut D c):ℚ)*modulus (cut D b) = a*u^2
  squareB : ∃ v : ℚ, (modulus (cut D b):ℚ) = b*v^2
  squareC : ∃ w : ℚ, (modulus (cut D c):ℚ) = c*w^2

theorem SplitRow.label (g : SplitRow p N D L K U V) (t : EveryTriple U V a b c)
    (normP : padicValRat p a % 2 = 0) (eq : D.primeFactors = m.toFinset) (sp : Spans N m)
    (hr : r ∈ N.primeFactors) (normR : padicValRat r a % 2 = 0)
    (ok : OldTests D a c) : LabelCertificate p N D a b c := by
  have sc := ok.2
  have sb := t.second g.sf.ne_zero ok.1 sc
  obtain ⟨sa,_,sn⟩ := g.normalized t normP eq sp hr normR
  refine ⟨g.admissible t normP sa sn sb,square_ratio t.ha ?_,square_ratio t.hb sb,
    square_ratio t.hc sc⟩
  have s := sc.mul sb
  rw [strip,strip,mul_mul_mul_comm,mul_comm c b] at s
  exact sq_link (mul_ne_zero t.hb t.hc) (by rw [←mul_assoc];exact t.norm) s

#print axioms EveryTriple.second
#print axioms SplitRow.label
end FourSelmer.Local
