module

public import CasselsRelations.Fresh

@[expose] public section
/-! Choose three inert primes with independent readings and a fourth
in the inverse product class. All four are 17 modulo 40. -/
namespace CasselsRelations.Primes.Seed
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {t : Request I J}
variable (s : Seed o t) {b : ℕ}

theorem inert_inverse {x y z : ℕ} (hx : Fresh s.N b x) (hy : Fresh s.N b y)
    (hz : Fresh s.N b z) (cut : ℕ) :
    ∃ w, Fresh s.N cut w ∧ x*y*z*w ≡ 1 [MOD s.N] := by
  have u := ((hx.cop s.positive).mul_left (hy.cop s.positive)).mul_left (hz.cop s.positive)
  obtain ⟨v,hv,inv⟩ := inverse s.positive.ne' u
  obtain ⟨w,large,pr,hw⟩ := ap_prime s.positive.ne' hv (max s.N cut)
  have fixed := (hw.mul_left _).trans inv
  have old := (hx.2.2.2.mul hy.2.2.2).mul hz.2.2.2
  have cls : w ≡ 17 [MOD 40] := by
    apply Nat.ModEq.cancel_left_of_coprime (c := 17*17*17) (by decide)
    exact ((old.symm.mul_right _).trans (fixed.of_dvd s.forty)).trans (by decide)
  exact ⟨w,⟨pr,(le_max_left _ _).trans_lt large,(le_max_right _ _).trans_lt large,cls⟩,fixed⟩

theorem read_flip {l} (f : Fresh s.N b l) (i : J) :
    nb l (s.q i) = nb (s.q i) l := by
  have ne := (Nat.coprime_primes (s.prime i) f.1).mp
    (((f.cop s.positive).of_dvd_right (s.q_dvd i)).symm)
  rw [reciprocity (s.prime i) f.1 (by have := s.gt i; omega)
    (by have := s.high.trans f.2.1; omega) ne, f.epsilon,mul_zero,zero_add]

theorem fourth {x y z w : ℕ} (hx : Fresh s.N b x) (hy : Fresh s.N b y)
    (hz : Fresh s.N b z) (hw : Fresh s.N b w)
    (prod : x*y*z*w ≡ 1 [MOD s.N]) (i : J) :
    nb w (s.q i) = nb x (s.q i) + nb y (s.q i) + nb z (s.q i) := by
  have cop {l} (f : Fresh s.N b l) := ((f.cop s.positive).of_dvd_right (s.q_dvd i)).symm
  have xy := (cop hx).mul_right (cop hy)
  have a := nb_congr (prod.of_dvd (s.q_dvd i))
  rw [nb_mul (s.prime i) (xy.mul_right (cop hz)) (cop hw),
    nb_mul (s.prime i) xy (cop hz), nb_mul (s.prime i) (cop hx) (cop hy),
    nb_zero.mpr (by simp : IsSquare ((1:ℕ) : ZMod (s.q i)))] at a
  rw [s.read_flip hw i,s.read_flip hx i,s.read_flip hy i,s.read_flip hz i]
  exact add_left_cancel (a.trans (twice _).symm)

theorem choose_four (b : ℕ) (f g : J → F) :
    ∃ x y z w, x < y ∧ y < z ∧ z < w ∧ Batch s.N b {x,y,z,w} ∧
      (∀ i, nb x (s.q i) = 0) ∧ (∀ i, nb y (s.q i) = f i) ∧
      (∀ i, nb z (s.q i) = g i) ∧ (∀ i, nb w (s.q i) = f i + g i) := by
  obtain ⟨x,hx,ex⟩ := s.fresh_prime b 0
  obtain ⟨y,hy,ey⟩ := s.fresh_prime x f
  obtain ⟨z,hz,ez⟩ := s.fresh_prime y g
  have xy := hy.2.2.1
  have yz := hz.2.2.1
  have fy : Fresh s.N b y := ⟨hy.1,hy.2.1,hx.2.2.1.trans xy,hy.2.2.2⟩
  have fz : Fresh s.N b z := ⟨hz.1,hz.2.1,fy.2.2.1.trans yz,hz.2.2.2⟩
  obtain ⟨w,hw,prod⟩ := s.inert_inverse hx fy fz z
  have zw := hw.2.2.1
  have fw : Fresh s.N b w := ⟨hw.1,hw.2.1,fz.2.2.1.trans zw,hw.2.2.2⟩
  refine ⟨x,y,z,w,xy,yz,zw,⟨?_,?_⟩,ex,ey,ez,?_⟩
  · intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> assumption
  · have a : x ∉ ({y,z,w} : Finset ℕ) := by simp; omega
    have c : y ∉ ({z,w} : Finset ℕ) := by simp; omega
    rw [prod_insert a,prod_insert c,prod_insert (by simp [zw.ne]),prod_singleton,
      ← mul_assoc,← mul_assoc]
    exact prod
  intro i
  rw [s.fourth hx fy fz fw prod i,ex,ey,ez,Pi.zero_apply,zero_add]

end CasselsRelations.Primes.Seed
