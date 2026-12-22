import QDensityPrime

/-! The admissible classes modulo a squarefree integer have
cardinality at least R³ divided by the divisor count of R. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Arc.Census
noncomputable section
variable {m n : ℕ} {G : Rect}

def divide (h : m.Coprime n) : Vec4 (m*n) ≃ Vec4 m × Vec4 n :=
  let u := Conic.split h
  (u.prodCongr u).trans (Equiv.prodProdProdComm _ _ _ _)

lemma crt (h : m.Coprime n) (x : Vec4 (m*n)) :
    G.good x ↔ G.good (divide h x).1 ∧ G.good (divide h x).2 := by
  let e := ZMod.chineseRemainder h
  unfold Rect.good
  rw [←e.injective.eq_iff]
  simp only [map_add,map_sub,map_mul,map_intCast,Prod.ext_iff,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.fst_mul,Prod.snd_mul,
    pow_two,Prod.fst_intCast,Prod.snd_intCast]
  rfl

lemma multiplicative [NeZero m] [NeZero n] (G : Rect) (h : m.Coprime n) :
    count G (m*n) = count G m * count G n := by
  have e : (points G (m*n)).map (divide h).toEmbedding = points G m ×ˢ points G n := by
    ext x
    obtain ⟨z,rfl⟩ := (divide h).surjective x
    rw [mem_product,mem_map]
    simp only [points,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply,
      Equiv.apply_eq_iff_eq,exists_eq_right,crt h]
  rw [count,←card_map (divide h).toEmbedding,e,card_product]
  rfl

private def Enough (G : Rect) (m : ℕ) : Prop := ∀ [NeZero m],
  G.reg m → m^3 ≤ m.divisors.card * count G m

private lemma one (G : Rect) : Enough G 1 := by
  intro _ _
  have q (x : Vec4 1) : G.good x := Subsingleton.elim _ _
  rw [count,points,filter_true_of_mem (fun x _ => q x)]
  simp [Vec4,Four]

private lemma power (G : Rect) (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    Enough G (p^e) := by
  intro _ hr
  have a : e = 1 := by
    by_contra v
    exact Nat.squarefree_iff_prime_squarefree.mp hr.1 p hp
      (by rw [←sq]; exact pow_dvd_pow p (by omega))
  have u : Enough G p := by
    intro _ b
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.Prime.divisors hp]
    simpa [hp.ne_one.symm] using prime b
  have v : Enough G (p^e) := (congrArg (Enough G) (show p^e = p by rw [a,pow_one])).mpr u
  exact v hr

private lemma composite (G : Rect) (m n : ℕ) (hm : 1 < m) (hn : 1 < n)
    (hc : m.Coprime n) (u : Enough G m) (v : Enough G n) : Enough G (m*n) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  intro _ h
  obtain ⟨a,b⟩ := (Nat.squarefree_mul hc).mp h.1
  obtain ⟨c,d⟩ := Nat.coprime_mul_iff_left.mp h.2
  rw [hc.card_divisors_mul,multiplicative G hc,mul_pow,mul_mul_mul_comm]
  exact Nat.mul_le_mul (u ⟨a,c⟩) (v ⟨b,d⟩)

theorem lower [NeZero m] (h : G.reg m) : m^3 ≤ m.divisors.card * count G m := by
  have z : Enough G 0 := by intro t;exact (t.out rfl).elim
  have a := Nat.recOnPosPrimePosCoprime (motive:=Enough G) (power G) z
    (one G) (composite G) m
  exact a h

#print axioms lower
end
end FourSelmer.Arc.Census
