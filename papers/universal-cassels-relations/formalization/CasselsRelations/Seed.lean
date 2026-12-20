module

public import CasselsRelations.Diagonal

@[expose] public section

/-! Stage A of Proposition 4.2. One extra inert prime imposes the entire
diagonal and the prescribed progression, with no choice of a preferred
root of five. The theorem applies even if the list of split primes is empty. -/
namespace CasselsRelations.Primes
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {t : Request I J}

def Admissible (o : Old I) (D : ℕ) : Prop :=
  0 < D ∧ Squarefree D ∧ D ≡ o.d [MOD o.M]

theorem Old.gt (o : Old I) : 5 < o.M :=
  lt_of_lt_of_le (by decide : 5 < 40) (Nat.le_of_dvd o.pos o.dvd)

theorem Old.five (o : Old I) : 5 ∣ o.M := dvd_trans (by decide : 5 ∣ 40) o.dvd

structure Seed (o : Old I) (t : Request I J) where
  q : J → ℕ
  pos : SplitOn o t univ q
  l : ℕ
  pr : l.Prime
  large : o.M < l
  inert : nb l 5 = 1
  co : l.Coprime (∏ i, q i)
  cls : (∏ i, q i)*l ≡ o.d [MOD o.M]
  diagonal : ∀ i g, Root (q i) g → nb (q i) (diag ((∏ j, q j)*l) (q i) g) = t.R i i

namespace Seed
variable (s : Seed o t)

def D : ℕ := (∏ i, s.q i)*s.l

theorem admissible : Admissible o s.D :=
  ⟨Nat.mul_pos s.pos.sys.prod_pos s.pr.pos,
    (Nat.squarefree_mul s.co.symm).mpr ⟨s.pos.sys.squarefree,s.pr.prime.squarefree⟩,s.cls⟩

theorem dvd (i : J) : s.q i ∣ s.D :=
  dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem s.q (mem_univ i)) _

theorem prime (i : J) : (s.q i).Prime := s.pos.sys.prime i (mem_univ _)

theorem gt (i : J) : 5 < s.q i := o.gt.trans (s.pos.large i (mem_univ _))

theorem root (i : J) : ∃ g, Root (s.q i) g :=
  root_exists (s.prime i) (s.gt i) (mod40_prop (s.pos.cls i (mem_univ _))).1

theorem diag_unit (i : J) {g} (h : Root (s.q i) g) :
    (s.q i).Coprime (diag s.D (s.q i) g) := by
  rw [D,diag_mul (Finset.dvd_prod_of_mem s.q (mem_univ _))]
  exact ((stripped s.pos.sys i).mul_right (factor_unit (s.prime i) (s.gt i) h)).mul_right
    (s.co.symm.of_dvd_left (Finset.dvd_prod_of_mem s.q (mem_univ _)))

end Seed

/-- All split primes of D are fresh, aligned with the given positions.
The inert correction prime may be required to exceed any bound. -/
theorem seed (o : Old I) (t : Request I J) (bound : ℕ) :
    ∃ s : Seed o t, bound < s.l := by
  classical
  obtain ⟨q,h⟩ := split o t univ
  let Q := ∏ i, q i
  have pr (i : J) := h.sys.prime i (mem_univ _)
  have gt (i : J) := o.gt.trans (h.large i (mem_univ _))
  have cl (i : J) := (mod40_prop (h.cls i (mem_univ _))).1
  have q1 : Q ≡ 1 [MOD 5] :=
    Finset.prod_induction q (fun x => x ≡ 1 [MOD 5])
      (fun _ _ a b => by simpa using a.mul b) (Nat.ModEq.refl _) (fun i _ => cl i)
  choose g hg using fun i => root_exists (pr i) (gt i) (cl i)
  obtain ⟨z,hz,inv⟩ := inverse o.pos.ne' h.sys.prod_cop.symm
  let b (i : J) := t.R i i + nb (q i) (diag Q (q i) (g i))
  obtain ⟨l,hl,pl,el,bl⟩ := prime_bits h.sys o.pos.ne' (hz.mul_left o.unit) b
    (max bound (max o.M Q))
  have lm := (le_max_left o.M Q).trans_lt ((le_max_right _ _).trans_lt hl)
  have lq := (le_max_right o.M Q).trans_lt ((le_max_right _ _).trans_lt hl)
  have co : l.Coprime Q := pl.coprime_iff_not_dvd.mpr
    (fun d => (Nat.le_of_dvd h.sys.prod_pos d).not_gt lq)
  have cls : Q*l ≡ o.d [MOD o.M] := by
    apply (el.mul_left Q).trans
    rw [← mul_assoc]
    exact (inv.mul_right _).trans (by rw [one_mul])
  have e3 : l ≡ 3 [MOD 5] := by
    have x := (cls.of_dvd o.five).trans (o.class40.of_dvd (show 5 ∣ 40 by decide))
    have y := (q1.mul_right l).symm.trans x
    rwa [one_mul] at y
  have inert := inert5 l pl (o.gt.trans lm) (.inr e3)
  refine ⟨⟨q,h,l,pl,lm,inert,co,cls,?_⟩,(le_max_left _ _).trans_lt hl⟩
  intro i f hf
  have dv : q i ∣ Q := Finset.dvd_prod_of_mem q (mem_univ _)
  have unit : (q i).Coprime (diag Q (q i) f) := (stripped h.sys i).mul_right (factor_unit (pr i) (gt i) hf)
  have eq : nb (q i) (diag Q (q i) f) = nb (q i) (diag Q (q i) (g i)) := by
    rw [diag,diag,nb_mul (pr i) (stripped h.sys i) (factor_unit (pr i) (gt i) hf),
      nb_mul (pr i) (stripped h.sys i) (factor_unit (pr i) (gt i) (hg i)),
      factor_bit (pr i) (gt i) hf (hg i)]
  rw [diag_mul dv, nb_mul (pr i) unit (co.symm.of_dvd_left dv),eq,bl i (mem_univ _)]
  unfold b
  rw [add_left_comm,twice,add_zero]

theorem unbounded_seeds (o : Old I) (t : Request I J) :
    Set.Infinite {D | ∃ s : Seed o t, D = s.D ∧ Admissible o D} := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨s,h⟩ := seed o t n
  exact ⟨s.D,⟨s,rfl,s.admissible⟩,h.trans_le
    (Nat.le_of_dvd s.admissible.1 (dvd_mul_left _ _))⟩

end CasselsRelations.Primes
