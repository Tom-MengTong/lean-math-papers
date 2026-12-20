module

public import CasselsArithmetic.SmallPlaceMark
public import CasselsArithmetic.TraceCriteria

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace SmallPlace
open Mixed
open Primes CasselsRelations.Frame
variable {r : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

open Delta
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "V" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 8

variable {I : Type} [Fintype I] {b : I → Row} [∀ i, (Xcurve (b i) D).IsElliptic]
    (w : ∀ i, Good (b i) D) (M : Eight (rows h h hg)) (L : ∀ i, Eight (rows h (w i) hg))
    (ev : Even (Fintype.card I)) {a : ℤ} (j : (∏ i, (b i).N) = a^2)

local notation "B" => sumGap h hg w M L
local notation "P" => globalLabel h hg
local notation "T₀" => T r D

variable {K : Type} [Field K] [CharZero K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "A" => Xcurve r D
local notation "X" => ((Xcurve r D)⁄K)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2
local notation "H" => AbsoluteGaloisGroup K
local notation "Z" => Z1 (AbsoluteGaloisGroup K) (WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄K) 2)

open LocalEight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {x y : Z1 (AbsoluteGaloisGroup K) (WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄K) 2)}
    {c d : I → Br K}
theorem zero_left (known : Known h hg w τ x y c)
    (hx : H1pi _ _ x = 0) : ∑ i, c i = 0 :=
  Finset.sum_eq_zero fun i _ => (known.2 i).2.zero_left hx known.1 (known.2 i).1

theorem zero_right (known : Known h hg w τ x y c)
    (hy : H1pi _ _ y = 0) : ∑ i, c i = 0 :=
  Finset.sum_eq_zero fun i _ => (known.2 i).2.zero_right hy

theorem same_right (known : Known h hg w τ x y c) (self : Known h hg w τ x x d)
    (hy : H1pi _ _ x = H1pi _ _ y) : ∑ i, c i = ∑ i, d i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨l,v,s,r₀,t⟩ := (known.2 i).2
  obtain ⟨l',v',j',a',i'⟩ := (self.2 i).2.congr rfl hy
  exact t.symm.trans ((independent s r₀ j' a' known.1 (known.2 i).1).trans i')

include M L ev j in
theorem hh (q : Trace.InField b 1) (known : Known h hg w τ x y c)
    (hx : H1pi _ _ x = 0 ∨ H1pi _ _ x = Twist.mark r D K) : ∑ i, c i = 0 := by
  rcases hx with e|e
  · exact zero_left h hg w τ known e
  obtain ⟨d,r₀,t⟩ := marked_value h hg w M L τ known e
  rw [t,zero_class h hg w M L ev j τ q (Or.inr rfl) d r₀,map_zero]
  rfl

include τ in
theorem fixes {a : ℕ} {z : Closure} (sq : IsSquare (a:K)) (hz : z^2 = a) (v : H) :
    absoluteGaloisGroupMap τ v z = z := by
  obtain ⟨d,t⟩ := sq
  have q : (τ z)^2 = (algebraMap K (SeparableClosure K) d)^2 := by
    rw [← map_pow,hz,← map_pow,pow_two,← t,map_natCast,map_natCast]
  apply τ.injective
  erw [absoluteGaloisGroupMap_commutes τ v z]
  change v (τ z) = τ z
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with e|e <;> rw [e] <;> simp

include M L ev j in
theorem middle {J : Type} [Fintype J] {o : Old J}
    (cert : ∀ i, Certified (b i) o.d) (cov : ∀ i, covered o (b i))
    (a₁ : IsSquare (5:K)) (a₂ : ∀ i, IsSquare (o.p i:K))
    (known : Known h hg w τ x y c)
    (hx : H1pi _ _ x = 0 ∨ H1pi _ _ x = Twist.mark r D K) : ∑ i, c i = 0 := by
  rcases hx with e|e
  · exact zero_left h hg w τ known e
  obtain ⟨d,r₀,t⟩ := marked_value h hg w M L τ known e
  have z : d = 0 := by
    apply Subtype.ext
    funext v
    let σ := absoluteGaloisGroupMap τ v
    have fixed : σ g = g := fixes τ (a := 5) (by simpa using a₁) (by simpa using hg) v
    have q : ∀ i, Mixed.Reads σ (o.p i) 0 := by
      intro i
      obtain ⟨u,⟨x,l,_⟩⟩ := Mixed.Reads.exists_bit (show σ (o.p i:Closure) = o.p i by simp)
      exact ⟨x,l,by simp [show σ x = x from fixes τ (a₂ i) l v]⟩
    have u₀ := Trace.read_diag hg cert cov j (u := fun _ => 0) fixed q
      (on_split h hg w M L ev fixed).2
    simp only [mul_zero,Finset.sum_const_zero] at u₀
    rw [r₀,separate h hg u₀ (lower_zero h hg w M L ev j σ),map_zero]
    rfl
  simp [t,z]

end SmallPlace
end
end CasselsRelations.Arith
