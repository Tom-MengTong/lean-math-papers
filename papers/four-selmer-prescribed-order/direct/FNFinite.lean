import FNRat

/-! Finiteness of the actual 2-Selmer group of a rational curve in
the split family, with no local divisor hypothesis or coprimality. -/
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
open FourSelmer.Local
namespace FourSelmer.Pick
variable {τ : QFinPlaces} {σ : QRealPlace} {d P M a b c : ℚ}
  [(Family.curve d P M).IsElliptic]
  {x : Two (Family.curve d P M) τ σ}

lemma Represents.rational (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (h : Represents x (2*d*P) (2*d*M) a b c) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ IsSquare (a*b*c) := by
  let z := explicit₂ (Family.curve d P M) τ σ (Multiplicative.ofAdd x)
  have hh := (((Family.curve d P M).toAffine.mem_selmerGroup₂_iff ℤ
    (fun _ : Unit => ℝ)).mp z.property).1
  obtain ⟨e,i,j,k⟩ := Family.Writes.norm (Family.separated hd hp hm hs) h
  exact ⟨i,j,k,e.mp hh⟩

lemma Represents.finite_support (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (h : Represents x (2*d*P) (2*d*M) a b c) :
    let S := Local.bad (2*d*P) (2*d*M)
    Small S a ∧ Small S b ∧ Small S c := by
  obtain ⟨A,B,C,F⟩ := h.rational hd hp hm hs
  have e := Family.separated hd hp hm hs
  exact support A B C F e.first e.second e.both
    (fun p _ => h.local_all p hd hp hm hs)

theorem finite_two (τ : QFinPlaces) (σ : QRealPlace)
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0) :
    Finite (Two (Family.curve d P M) τ σ) := by
  classical
  let W := Family.curve d P M
  have repr (x : Two W τ σ) : ∃ a b c, Represents x (2*d*P) (2*d*M) a b c :=
    Family.triple_exists W.toAffine _ _ (explicit₂ W τ σ (Multiplicative.ofAdd x))
  choose a b c F using repr
  let S := Local.bad (2*d*P) (2*d*M)
  let v (x : Two W τ σ) := (Local.code S (a x),Local.code S (b x),Local.code S (c x))
  refine Finite.of_injective v ?_
  intro x y h
  simp only [v,Prod.mk.injEq] at h
  obtain ⟨i,j,k⟩ := (F x).finite_support hd hp hm hs
  obtain ⟨i',j',k'⟩ := (F y).finite_support hd hp hm hs
  obtain ⟨r,hr⟩ := code_like i i' h.1
  obtain ⟨s,hs'⟩ := code_like j j' h.2.1
  obtain ⟨t,ht⟩ := code_like k k' h.2.2
  exact (F x).compare (F y) (Family.separated hd hp hm hs) hr hs' ht

#print axioms Represents.rational
#print axioms Represents.finite_support
#print axioms finite_two
end FourSelmer.Pick
