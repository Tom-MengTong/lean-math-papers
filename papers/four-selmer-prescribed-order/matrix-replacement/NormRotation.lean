import LocalWord

/-! A sign-reversing permutation at one prime of a compound modulus.
It fixes the norm modulo the *whole* modulus, including nonunits. -/
open FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
abbrev Plane (R : ℕ) := ZMod R × ZMod R
def reduce (q : ℕ) {R : ℕ} (x : Plane R) : Plane q := (x.1.cast, x.2.cast)
def plane (R : ℕ) (x : ℤ × ℤ) : Plane R := (↑x.1,↑x.2)
def N {R : ℕ} (A : ℤ) (x : Plane R) : ZMod R := x.1^2 - A*x.2^2

variable {q m R : ℕ}
lemma reduce_plane (h : q ∣ R) (x : ℤ × ℤ) : reduce q (plane R x) = plane q x :=
  Prod.ext (ZMod.cast_intCast h _) (ZMod.cast_intCast h _)

lemma reduce_reduce (h : q ∣ m) (h' : m ∣ R) (x : Plane R) :
    reduce q (reduce m x) = reduce q x := by
  have H (a : ZMod R) := DFunLike.congr_fun (ZMod.castHom_comp h h') a
  exact Prod.ext (H _) (H _)

lemma N_reduce (h : q ∣ R) (A : ℤ) (x : Plane R) :
    (N A x).cast = N A (reduce q x) := by
  change ZMod.castHom h (ZMod q) (x.1^2 - A*x.2^2) = _
  rw [map_sub,map_pow,map_mul,map_intCast,map_pow]
  rfl

lemma crt_pair (h : q.Coprime m) (x : Plane (q*m)) :
    ((pairCRT h) (x,())).1 = reduce q x ∧
    ((pairCRT h) (x,())).2.1 = reduce m x := by
  have hq (a : ZMod (q*m)) : (ZMod.chineseRemainder h a).1 = (a.cast : ZMod q) :=
    DFunLike.congr_fun (RingHom.ext_zmod
      ((RingHom.fst _ _).comp (ZMod.chineseRemainder h).toRingHom)
      (ZMod.castHom (dvd_mul_right q m) (ZMod q))) a
  have hm (a : ZMod (q*m)) : (ZMod.chineseRemainder h a).2 = (a.cast : ZMod m) :=
    DFunLike.congr_fun (RingHom.ext_zmod
      ((RingHom.snd _ _).comp (ZMod.chineseRemainder h).toRingHom)
      (ZMod.castHom (dvd_mul_left m q) (ZMod m))) a
  exact ⟨Prod.ext (hq _) (hq _),Prod.ext (hm _) (hm _)⟩

lemma crt_inj (h : q.Coprime m) (a b : ZMod (q*m))
    (hq : (a.cast : ZMod q) = b.cast) (hm : (a.cast : ZMod m) = b.cast) : a=b := by
  have e (u : ZMod (q*m)) : ZMod.chineseRemainder h u = (u.cast,u.cast) := by
    have ha := congrArg Prod.fst (crt_pair h (u,u)).1
    have hb := congrArg Prod.fst (crt_pair h (u,u)).2
    exact Prod.ext ha hb
  exact (ZMod.chineseRemainder h).injective ((e a).trans ((Prod.ext hq hm).trans (e b).symm))

lemma lift_rotation (h : q.Coprime m) (hr : R = q*m)
    (A : ℤ) (S : Plane q → ℂ) (e : Equiv.Perm (Plane q))
    (hn : ∀ u, N A (e u) = N A u) (hs : ∀ u, S (e u) = -S u) :
    ∃ τ : Equiv.Perm (Plane R), (∀ x, N A (τ x) = N A x) ∧
      (∀ x, S (reduce q (τ x)) = -S (reduce q x)) ∧
      ∀ l, l ∣ m → ∀ x, reduce l (τ x) = reduce l x := by
  subst R
  let E := (Equiv.prodPUnit (Plane (q*m))).symm.trans
    ((pairCRT (Y := PUnit) h).trans ((Equiv.refl _).prodCongr (Equiv.prodPUnit _)))
  have Eeq (u : Plane (q*m)) : E u = (reduce q u,reduce m u) :=
    Prod.ext (crt_pair h u).1 (crt_pair h u).2
  let τ := E.trans ((e.prodCongr (Equiv.refl _)).trans E.symm)
  have T (x : Plane (q*m)) : reduce q (τ x) = e (reduce q x) ∧
      reduce m (τ x) = reduce m x := by
    have He : E (τ x) = (e (E x).1,(E x).2) := E.apply_symm_apply _
    rw [Eeq,Eeq x] at He
    exact Prod.ext_iff.mp He
  refine ⟨τ,fun x => crt_inj h _ _ ?_ ?_,fun x => by rw [(T x).1,hs],?_⟩
  · rw [N_reduce (dvd_mul_right q m),N_reduce (dvd_mul_right q m),(T x).1,hn]
  · rw [N_reduce (dvd_mul_left m q),N_reduce (dvd_mul_left m q),(T x).2]
  · intro l hl x
    rw [← reduce_reduce hl (dvd_mul_left m q), (T x).2,
      reduce_reduce hl (dvd_mul_left m q)]

theorem rotation [Fact q.Prime] (ho : q ≠ 2) (h : q.Coprime m) (hr : R = q*m)
    (A : ℤ) (δ : ZMod q) (hd : δ ≠ 0) (ha : δ^2 = A) :
    ∃ τ : Equiv.Perm (Plane R), (∀ x, N A (τ x) = N A x) ∧
      (∀ x, splitChar δ (reduce q (τ x)) = -splitChar δ (reduce q x)) ∧
      ∀ l, l ∣ m → ∀ x, reduce l (τ x) = reduce l x := by
  have hF : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 : (2 : ZMod q) ≠ 0 := by
    have hp := (Fact.out : q.Prime).two_le
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff (ZMod q) q]
    exact fun H => ho (le_antisymm (Nat.le_of_dvd (by decide) H) hp)
  obtain ⟨e,hn,hs⟩ := norm_switch hd h2 ha hF
  exact lift_rotation h hr A (splitChar δ) e hn hs

#print axioms rotation
end
end FourSelmer.NormGrid
