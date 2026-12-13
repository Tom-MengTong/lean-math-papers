module

public import VisibilityTwins.AtTwo
public import VisibilityTwins.AtFive

@[expose] public section

/-! Classification of squarefree integers whose homogeneous quartic
has a point at every completion of the rationals. -/

namespace VisibilityTwins
open Quartic

namespace Input

def R (i : Input) := 390 * (i.u*i.v*i.q)

variable (i : Input)
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma R_eq : (i.R : ℤ) = 390*i.D := by
  unfold R D
  rw [i.UV_eq]
  push_cast
  rfl

lemma D_nat : ((i.u*i.v*i.q : ℕ) : ℤ) = i.D := by
  rw [D, i.UV_eq]
  push_cast
  rfl

lemma D_squarefree : Squarefree (i.u*i.v*i.q) := by
  have cuv := (Nat.coprime_primes i.primeU i.primeV).mpr i.uv
  have cuq := (Nat.coprime_primes i.primeU i.primeQ).mpr i.uq
  have cvq := (Nat.coprime_primes i.primeV i.primeQ).mpr i.vq
  exact Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨cuq,cvq⟩,
    Nat.squarefree_mul_iff.mpr ⟨cuv,i.primeU.prime.squarefree,i.primeV.prime.squarefree⟩,
    i.primeQ.prime.squarefree⟩

lemma D_progression : (i.u*i.v*i.q) % 1560 = 569 := by
  have h : (i.D : ZMod 1560) = 569 := by
    obtain ⟨x,hx⟩ := i.Uprog
    obtain ⟨y,hy⟩ := i.Vprog
    rw [D,i.eqn,hx,hy,normForm]
    push_cast
    reduce_mod_char
  rw [← i.D_nat,Int.cast_natCast] at h
  rw [← ZMod.val_natCast,h]; decide

lemma R_squarefree : Squarefree i.R := by
  apply Nat.squarefree_mul_iff.mpr
  refine ⟨?_,?_,i.D_squarefree⟩
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
  have e := i.D_progression
  have h : (i.u*i.v*i.q) % 390 = 179 := by omega
  rw [h]; decide
  rw [show 390 = 2*3*5*13 by decide, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
  exact ⟨by decide, ⟨by decide, ⟨by decide, Nat.prime_two.prime.squarefree,
    Nat.prime_three.prime.squarefree⟩, (show Nat.Prime 5 by norm_num).prime.squarefree⟩,
    (show Nat.Prime 13 by norm_num).prime.squarefree⟩

def Everywhere (i : Input) (d : ℤ) : Prop :=
  Soluble ℝ d (390*i.D) ∧ ∀ p : ℕ, ∀ [_hp : Fact p.Prime], Soluble ℚ_[p] d (390*i.D)

def PrimitiveLocal (i : Input) (d : ℕ) : Prop :=
  ∀ p : ℕ, ∀ [_hp : Fact p.Prime], Local p d i.R

lemma primitive_of_everywhere {d : ℕ} (hs : Squarefree d) (h : i.Everywhere d) :
    i.PrimitiveLocal d := by
  intro p hp
  rw [i.R_eq]
  apply normalize _ (h.2 p)
  rw [← Nat.cast_pow, Int.natCast_dvd_natCast, sq]
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp.out

lemma odd_class {d : ℕ} (hs : Squarefree d) (h : i.PrimitiveLocal d) : ¬2 ∣ d := by
  rintro ⟨a,hd⟩
  have ha := cofactor (p:=2) hs hd
  have e := i.D_progression
  have hr : (195 * (i.u*i.v*i.q)) % 4 = 3 := by omega
  apply atTwo ha hr
  have h2 := h 2
  rw [hd,R,show 390 = 2*195 by decide,mul_assoc] at h2
  exact h2

lemma support_dvd {d p : ℕ} [hp : Fact p.Prime] (hs : Squarefree d)
    (h : i.PrimitiveLocal d) (hd : p ∣ d) : p ∣ i.R := by
  obtain ⟨a,he⟩ := hd
  have h1 := h p
  rw [he] at h1
  apply support (cofactor hs he) h1
  intro hh
  have hyp : p ∣ 4160 := (red_dvd 4160).mp (by simpa using hh)
  have hz : p ∣ 390^6 := dvd_trans hyp (by decide)
  exact dvd_mul_of_dvd_left (hp.out.dvd_of_dvd_pow hz) _

lemma residue {d p : ℕ} [Fact p.Prime] (hs : Squarefree d)
    (h : i.PrimitiveLocal d) (hd : p ∣ d) : IsSquare (65 : ZMod p) := by
  obtain ⟨r,hr⟩ := i.support_dvd hs h hd
  obtain ⟨a,he⟩ := hd
  have h1 := h p
  rw [he,hr] at h1
  obtain ⟨s,_,e,_⟩ := root_of_reduction (cofactor hs he) (cofactor i.R_squarefree hr) h1
  exact (isSquare_iff_exists_sq _).mpr ⟨s,e.symm⟩

private lemma three_nonsquare : ∀ x : ZMod 3, (65:ZMod 3) ≠ x*x := by decide

lemma remaining_support {d : ℕ} (hs : Squarefree d) (h : i.PrimitiveLocal d) :
    d ∣ 65*i.q := by
  apply (Nat.factorization_le_iff_dvd hs.ne_zero (by have := i.q_gt; positivity)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ d
    · suffices p ∣ 65*i.q from
        le_trans (hs.natFactorization_le_one p) (hp.factorization_pos_of_dvd
          (by have := i.q_gt; positivity) this)
      have : Fact p.Prime := ⟨hp⟩
      have he := i.support_dvd hs h hd
      have hsq := i.residue hs h hd
      rw [R,show 390 = 2*3*65 by decide,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,
        hp.dvd_mul,hp.dvd_mul] at he
      rcases he with (((h2|h3)|h65)|((hu|hv)|hq))
      · have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2
        exact (i.odd_class hs h (e ▸ hd)).elim
      · have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3
        subst p
        obtain ⟨x,hx⟩ := hsq
        exfalso
        exact three_nonsquare x hx
      · exact dvd_mul_of_dvd_left h65 _
      · have e : p = i.u := (Nat.prime_dvd_prime_iff_eq hp i.primeU).mp hu
        subst p
        exact ((legendreSym.eq_neg_one_iff _).mp i.inert_u (by simpa using hsq)).elim
      · have e : p = i.v := (Nat.prime_dvd_prime_iff_eq hp i.primeV).mp hv
        subst p
        exact ((legendreSym.eq_neg_one_iff _).mp i.inert_v (by simpa using hsq)).elim
      · exact dvd_mul_of_dvd_right hq _
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _


lemma after_five {d : ℕ} (hs : Squarefree d) (h : i.PrimitiveLocal d) :
    ∃ j b : ℕ, (j = 1 ∨ j = 65) ∧ (b = 1 ∨ b = i.q) ∧ d = j*b := by
  obtain ⟨j,b,hj,hb,e⟩ := Nat.dvd_mul.mp (i.remaining_support hs h)
  have hb' := (Nat.dvd_prime i.primeQ).mp hb
  have eb : (b : ZMod 5) = 1 := by
    rcases hb' with he|he
    · simp [he]
    · rw [he, ← ZMod.natCast_mod, i.q_residues.2.1]; decide
  refine ⟨j,b,?_,hb',e.symm⟩
  have hl : Local 5 d (5*(78*(i.u*i.v*i.q)):ℕ) := by
    have h' := h 5
    rw [R, show 390 = 5*78 by decide, mul_assoc] at h'
    exact h'
  have hr : ((78*(i.u*i.v*i.q):ℕ):ZMod 5) ≠ 0 :=
    cofactor i.R_squarefree (by unfold R; ring)
  rw [← e] at hl
  have hj' : j = 1 ∨ j = 5 ∨ j = 13 ∨ j = 65 := by
    obtain ⟨l,r,hl',hr',e'⟩ := Nat.dvd_mul.mp (show j ∣ 5*13 from hj)
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hl' with rfl|rfl <;>
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp hr' with rfl|rfl <;> omega
  rcases hj' with e1|e5|e13|e65
  · exact Or.inl e1
  · rw [e5] at hl
    exact (atFiveRamified eb hr hl).elim
  · rw [e13] at hl
    exact (atFiveUnit (d:=13*b) (by rw [Nat.cast_mul,eb]; decide) hr hl).elim
  · exact Or.inr e65

/-- The split prime cannot occur, including in the representative 65q. -/
lemma no_norm_factor {j : ℕ} (hj : j = 1 ∨ j = 65) (hs : Squarefree (j*i.q)) :
    ¬ i.PrimitiveLocal (j*i.q) := by
  intro h
  have hq := h i.q
  let r := 390*(i.u*i.v)
  have er : i.R = i.q*r := by unfold R r; ring
  have ej : j*i.q = i.q*j := mul_comm _ _
  rw [er, ej] at hq
  obtain ⟨s,m,hsq,he⟩ := root_of_reduction (cofactor hs ej)
    (cofactor i.R_squarefree er) hq
  have hjq : IsSquare (j:ZMod i.q) := by
    rcases hj with h1 | h65
    · rw [h1,Nat.cast_one]; exact ⟨1, by simp⟩
    · rw [h65]; norm_num; exact ⟨s,by rw [← sq,hsq]⟩
  apply i.split_obstruction s hsq
  have er' : (r : ZMod i.q) = 390*((i.U : ZMod i.q)*i.V) := by
    unfold r
    rw [← Int.cast_mul, i.UV_eq]
    push_cast
    rfl
  rw [er'] at he
  convert hjq.mul (IsSquare.sq m) using 1
  linear_combination -he

/-- All the primitive p-adic tests, applied to an arbitrary positive
squarefree representative, leave exactly the two expected possibilities. -/
theorem primitive_only {d : ℕ} (hs : Squarefree d) (h : i.PrimitiveLocal d) :
    d = 1 ∨ d = 65 := by
  obtain ⟨j,b,hj,hb,e⟩ := i.after_five hs h
  rcases hb with he|he
  · simpa [e,he] using hj
  · rw [e,he] at h hs
    exact (i.no_norm_factor hj hs h).elim

/-- The full local-solubility classification on the homogeneous two-covering. -/
theorem descent_iff (d : ℤ) (hs : Squarefree d) :
    i.Everywhere d ↔ d = 1 ∨ d = 65 := by
  constructor
  · intro h
    have hd := positive (by have := i.D_pos; positivity) hs.ne_zero h.1
    have hn := Int.natAbs_of_nonneg hd.le
    have sf := Int.squarefree_natCast.mp (show Squarefree (d.natAbs : ℤ) by rwa [hn])
    have hl := i.primitive_of_everywhere sf (by rwa [hn])
    have := i.primitive_only sf hl
    omega
  · intro h
    have univ (K : Type) [Field K] : Soluble K d (390*i.D) := by
      rcases h with h1|h65
      · refine ⟨1,0,1,Or.inl one_ne_zero,?_⟩
        simp [form,h1]
      · refine ⟨0,1,3120*(i.D:K),Or.inr one_ne_zero,?_⟩
        rw [h65]
        unfold form
        push_cast
        ring
    exact ⟨univ ℝ, fun p _ => univ ℚ_[p]⟩

end Input
end VisibilityTwins
