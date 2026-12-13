module

public import VisibilityTwins.DualSmall

@[expose] public section

/-! The dual local images via the same split-prime obstruction. -/
namespace VisibilityTwins.Input
variable (i : Input)

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private lemma no3 : ∀ x : ZMod 3, x^2 ≠ 65 := by decide
def S := 195*(i.u*i.v*i.q)

lemma S_eq : (i.S:ℤ) = 195*i.D := by
  rw [S,← i.D_nat]
  push_cast
  rfl

lemma S_squarefree : Squarefree i.S :=
  Squarefree.squarefree_of_dvd (show i.S ∣ i.R from ⟨2,by unfold S R; ring⟩) i.R_squarefree

def DualLocal (d : ℤ) := ∀ p : ℕ, ∀ [_hp : Fact p.Prime], Dual.Local p d i.S

lemma dual_support {d : ℤ} (hs : Squarefree d) (h : i.DualLocal d) :
    d.natAbs ∣ 65*i.q := by
  have hsn := Int.squarefree_natAbs.mpr hs
  apply (Nat.factorization_le_iff_dvd hsn.ne_zero (by have := i.q_gt; positivity)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ d.natAbs
    · suffices p ∣ 65*i.q from
        le_trans (hsn.natFactorization_le_one p) (hp.factorization_pos_of_dvd
          (by have := i.q_gt; positivity) this)
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨a,he⟩ := Int.natCast_dvd.mpr hd
      have ha := Dual.cofactor hs he
      have hl := h p
      rw [he] at hl
      have hh : p ∣ i.S := by
        apply Dual.support ha hl
        intro hz
        exact dvd_mul_of_dvd_left (dvd_trans ((Quartic.red_dvd 65).mp (by simpa using hz))
          (show 65 ∣ 195 by decide)) _
      have hodd : p ≠ 2 := by
        rintro rfl
        have := i.D_progression
        unfold S at hh
        omega
      have h8 : (8:ZMod p) ≠ 0 := by
        intro hz
        have hd8 : p ∣ 2^3 := (Quartic.red_dvd 8).mp (by simpa using hz)
        exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd8))
      obtain ⟨r,hr⟩ := hh
      rw [hr] at hl
      obtain ⟨s,_,e,_⟩ := Dual.root_of_reduction ha (Quartic.cofactor i.S_squarefree hr) h8 hl
      have hsq : IsSquare (65:ZMod p) := ⟨s,by rw [←sq,e]⟩
      have hh : p ∣ i.S := ⟨_,hr⟩
      rw [S,show 195 = 3*65 by decide,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at hh
      rcases hh with ((h3|h65)|((hu|hv)|hq))
      · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
        subst p
        exact (no3 s e).elim
      · exact dvd_mul_of_dvd_left h65 _
      · have eq : p = i.u := (Nat.prime_dvd_prime_iff_eq hp i.primeU).mp hu
        subst p
        exact ((legendreSym.eq_neg_one_iff _).mp i.inert_u (by simpa using hsq)).elim
      · have eq : p = i.v := (Nat.prime_dvd_prime_iff_eq hp i.primeV).mp hv
        subst p
        exact ((legendreSym.eq_neg_one_iff _).mp i.inert_v (by simpa using hsq)).elim
      · exact dvd_mul_of_dvd_right hq _
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma dual_positive_list {d : ℤ} (hs : Squarefree d) (h : i.DualLocal d) :
    ∃ j b : ℕ, (j = 1 ∨ j = 5 ∨ j = 13 ∨ j = 65) ∧
      (b = 1 ∨ b = i.q) ∧ d = j*(b:ℤ) := by
  obtain ⟨j,b,hj,hb,e⟩ := Nat.dvd_mul.mp (i.dual_support hs h)
  have hb' := (Nat.dvd_prime i.primeQ).mp hb
  have hj' : j = 1 ∨ j = 5 ∨ j = 13 ∨ j = 65 := by
    obtain ⟨l,r,hl',hr',e'⟩ := Nat.dvd_mul.mp (show j ∣ 5*13 from hj)
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hl' with rfl|rfl <;>
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp hr' with rfl|rfl <;> omega
  refine ⟨j,b,hj',hb',?_⟩
  rw [← Nat.cast_mul,e]
  rcases Int.natAbs_eq d with he|he
  · exact he
  exfalso
  have h4 : d.natAbs % 4 = 1 := by
    rw [← e,Nat.mul_mod]
    have := i.q_residues.1
    have e4 : b % 4 = 1 := by omega
    rw [e4]
    rcases hj' with e|e|e|e <;> rw [e]
  apply Dual.at_two (d:=d) (R:=i.S) _ _ (h 2)
  · rw [he,Int.cast_neg,Int.cast_natCast,← ZMod.natCast_mod,h4]
    decide
  · have hS : i.S % 4 = 3 := by have := i.D_progression; unfold S; omega
    rw [← ZMod.natCast_mod,hS]; decide

lemma dual_after_five {d : ℤ} (hs : Squarefree d) (h : i.DualLocal d) :
    ∃ j b : ℕ, (j = 1 ∨ j = 65) ∧ (b = 1 ∨ b = i.q) ∧ d = j*(b:ℤ) := by
  obtain ⟨j,b,hj,hb,e⟩ := i.dual_positive_list hs h
  refine ⟨j,b,?_,hb,e⟩
  have eb : ((b:ℤ):ZMod 5) = 1 := by
    rw [Int.cast_natCast,← ZMod.natCast_mod]
    rcases hb with he | he
    · rw [he]; decide
    · rw [he,i.q_residues.2.1]; decide
  have hr : i.S = 5*(39*(i.u*i.v*i.q)) := by unfold S; ring
  have hm := Quartic.cofactor (p:=5) i.S_squarefree hr
  have hl := h 5
  rw [hr,e] at hl
  rcases hj with ej|ej|ej|ej
  · exact Or.inl ej
  · rw [ej] at hl; norm_num at hl
    exact (Dual.at_five_ramified eb hm hl).elim
  · rw [ej] at hl; norm_num at hl
    exact (Dual.at_five_unit (d:=13*(b:ℤ)) (by rw [Int.cast_mul, eb]; decide) hm hl).elim
  · exact Or.inr ej

/-- The two split-place tests differ by a nonzero square: the extra
minus sign is harmless since q is 1 modulo 4. -/
theorem dual_split_obstruction (s : ZMod i.q) (hs : s^2 = 65) :
    ¬ IsSquare ((i.U:ZMod i.q)*i.V*195*(-65+8*s)) := by
  have h16 : (16:ZMod i.q) ≠ 0 := by
    intro hz
    have hh := (Quartic.red_dvd (p:=i.q) 16).mp (by simpa using hz)
    have := Nat.le_of_dvd (show 0 < 16 by decide) hh
    have := i.q_gt
    omega
  have hn : 9-s ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at hs
    apply h16
    linear_combination hs
  have hm : IsSquare (-1:ZMod i.q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by
    have := i.q_residues.1
    omega)
  intro hw
  apply i.split_obstruction s hs
  convert (hw.mul hm).mul (IsSquare.sq (16/(9-s))) using 1
  field_simp
  linear_combination 390*(i.U:ZMod i.q)*i.V*(s+47)*hs

theorem dual_only {d : ℤ} (hs : Squarefree d) (h : i.DualLocal d) : d = 1 ∨ d = 65 := by
  obtain ⟨j,b,hj,hb,e⟩ := i.dual_after_five hs h
  rcases hb with he | he
  · rcases hj with h1|h65
    · simp [e,he,h1]
    · simp [e,he,h65]
  have ed : d = i.q*(j:ℤ) := by rw [e,he,mul_comm]
  have er : i.S = i.q*(195*(i.u*i.v)) := by unfold S; ring
  have h8 : (8:ZMod i.q) ≠ 0 := by
    intro hz
    have hh := (Quartic.red_dvd (p:=i.q) 8).mp (by simpa using hz)
    have := Nat.le_of_dvd (show 0 < 8 by decide) hh
    have := i.q_gt
    omega
  have hl := h i.q
  rw [ed,er] at hl
  obtain ⟨s,m,hsq,hm⟩ := Dual.root_of_reduction (Dual.cofactor hs ed)
    (Quartic.cofactor i.S_squarefree er) h8 hl
  have hjq : IsSquare ((j:ℤ):ZMod i.q) := by
    rcases hj with h1 | h65
    · rw [h1,Nat.cast_one,Int.cast_one]; exact IsSquare.one
    · rw [h65]; norm_num; exact ⟨s,by rw [← sq,hsq]⟩
  exfalso
  apply i.dual_split_obstruction s hsq
  convert hjq.mul (IsSquare.sq m) using 1
  rw [← Int.cast_mul, i.UV_eq]
  push_cast at *
  linear_combination -hm

def AtE (k : Type*) [Field k] (d : ℤ) : Prop :=
  Kummer.Realized (25350*(i.D:k)) (2471625*(i.D:k)^2) (d:k)

/-- The second local image calculation needs no Cassels ratio formula.
Already the finite places force the two classes. -/
theorem dual_images_iff (d : ℤ) (hs : Squarefree d) :
    (i.AtE ℝ d ∧ ∀ (p : ℕ) [Fact p.Prime], i.AtE ℚ_[p] d) ↔ d = 1 ∨ d = 65 := by
  constructor
  · intro h
    apply i.dual_only hs
    intro p hp
    apply Dual.normalize hs
    have hd : (i.D : ℚ_[p]) ≠ 0 := by exact_mod_cast i.D_pos.ne'
    have hdk : (d:ℚ_[p]) ≠ 0 := by exact_mod_cast hs.ne_zero
    have hv := (Kummer.cover_iff (E_smooth hd) hdk).mpr (h.2 p)
    rw [← Int.cast_natCast, i.S_eq]
    push_cast
    convert hv using 1 <;> ring
  · intro he
    have univ (k : Type) [Field k] [CharZero k] : i.AtE k d := by
      have hd : (i.D:k) ≠ 0 := by exact_mod_cast i.D_pos.ne'
      apply (Kummer.cover_iff (E_smooth hd) (show (d:k) ≠ 0 by exact_mod_cast hs.ne_zero)).mp
      rcases he with h1|h65
      · exact ⟨1,0,1,Or.inl one_ne_zero,by simp [h1]⟩
      · refine ⟨0,1,195*(i.D:k),Or.inr one_ne_zero,?_⟩
        rw [h65]
        push_cast
        ring
    exact ⟨univ ℝ, fun p _ => univ ℚ_[p]⟩

end VisibilityTwins.Input
