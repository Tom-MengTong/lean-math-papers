import TangentPool

/-! The ordinary prime square box. Applying it to D = -1 or D = 2
will supply the missing signs and the factor two in the norm data. -/
namespace FourSelmer.Place
open FourSelmer.Short
variable {q : ℕ} {d : ℤ}

lemma prime_ns (hq : q.Prime) : ¬IsSquare q := by
  intro h
  exact hq.not_dvd_one (hq.squarefree.dvd_of_isSquare_mul (y:=1) (by simpa using h))

lemma small_diff (hq : q.Prime) (x y : Fin (q.sqrt+1)) :
    ((x.val:ℤ)-y.val)^2 < (q:ℤ) := by
  have lt : q.sqrt^2 < q := (Nat.sqrt_le' q).lt_of_ne
    (fun e => prime_ns hq ⟨_,by rw [←sq,e]⟩)
  have ht : (q.sqrt:ℤ)^2 < q := by exact_mod_cast lt
  have hx : (x.val:ℤ) ≤ q.sqrt := by exact_mod_cast Nat.le_of_lt_succ x.isLt
  have hy : (y.val:ℤ) ≤ q.sqrt := by exact_mod_cast Nat.le_of_lt_succ y.isLt
  exact lt_of_le_of_lt (by
    nlinarith [show 0 ≤ ((q.sqrt:ℤ) - ((x.val:ℤ)-y.val)) *
      (q.sqrt + ((x.val:ℤ)-y.val)) from mul_nonneg (by omega) (by omega)]) ht

lemma prime_box (hq : q.Prime) (hd : IsSquare (d:ZMod q)) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x^2 < q ∧ y^2 < q ∧ (q:ℤ) ∣ x^2-d*y^2 := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨r,hr⟩ := hd
  let f : Fin (q.sqrt+1) × Fin (q.sqrt+1) → ZMod q := fun a => a.1.val - r*a.2.val
  have h : Fintype.card (ZMod q) < Fintype.card (Fin (q.sqrt+1) × Fin (q.sqrt+1)) := by
    simp only [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt q
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f h
  refine ⟨(a.1.val:ℤ)-b.1.val,(a.2.val:ℤ)-b.2.val,?_,small_diff hq _ _,small_diff hq _ _,?_⟩
  · by_contra! he
    exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_natCast,hr]
  have hz : (a.1.val:ZMod q) - b.1.val = r*(a.2.val-b.2.val) := by
    unfold f at e; linear_combination e
  rw [hz]; ring

lemma represent_neg (hq : q.Prime) (hd : IsSquare ((-1:ℤ):ZMod q)) :
    ∃ x y : ℤ, x^2-(-1)*y^2 = q := by
  obtain ⟨x,y,h,hx,hy,he⟩ := prime_box hq hd
  have hp : 0 < x^2-(-1)*y^2 := by rcases h with h|h <;> nlinarith [sq_pos_of_ne_zero h]
  have h₁ := divisor_zero (dvd_sub he (dvd_refl _)) (by omega) (by omega)
  exact ⟨x,y,sub_eq_zero.mp h₁⟩

lemma represent_two (hq : q.Prime) (hd : IsSquare ((2:ℤ):ZMod q)) :
    ∃ x y : ℤ, x^2-2*y^2 = q := by
  obtain ⟨x,y,h,hx,hy,he⟩ := prime_box hq hd
  have hn : x^2-2*y^2 ≠ 0 := fun hn =>
    nonzero_z (U:=1) (prime_ns Nat.prime_two) (x:=x) (y:=y) (z:=0)
      (h.imp_right Or.inl) (by simpa using hn) rfl
  have h₁ : x^2-2*y^2 ≤ -(q:ℤ) := by
    by_contra! e
    exact hn (divisor_zero he e (by nlinarith))
  have h₂ := divisor_zero (dvd_add he (dvd_refl _)) (by nlinarith) (by omega)
  refine ⟨x+2*y,x+y,?_⟩
  linear_combination -h₂

#print axioms represent_two
#print axioms represent_neg
end FourSelmer.Place
