import NVMaps
import NUEstimates
open FourSelmer.Pure
noncomputable section
namespace FourSelmer.Tower

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K)
  [W.IsElliptic]

theorem monotone_step (n : ℕ) [NeZero n] (v : 1<n) :
    width (n*2) (quotient W (n*2)) ≤ width n (quotient W n) := by
  have : Finite (S W n) := finite W _
  have : Finite (S W (n*2)) := finite W _
  exact decrease (kummer W n) (kummer W (n*2)) (down W n) (commute W n)
    (up W n) (comp W n) v (exponent W n)

theorem decreasing : Antitone (path W) := by
  apply antitone_nat_of_succ_le
  intro i
  have p : 1 < (2:ℕ)^(i+1) := Nat.one_lt_two_pow (by omega)
  exact monotone_step W ((2:ℕ)^(i+1)) p

variable (X : ℤ → WeierstrassCurve K) [∀ d, (X d).IsElliptic]

theorem actual_data {B : ℕ} {b : Change.Parity} {c : ℝ} (L : Sieve.Level B)
    (h : ∀ d, d≠0 → GroupType.elementary (X d).toAffine.Point)
    (v : ∀ d, d≠0 → Nat.card {x : (X d).toAffine.Point | (2:ℕ) • x=0}=4)
    (s : ∀ (u : ℕ), 0<u → ∀ d : ℤ, d≠0 → X ((u:ℤ)^2*d)=X d)
    (p : 0<c) (g : Change.Inputs B b (fun d => path (X d)) c) :
    Compare.Data (fun d => asRow (X d)) (fun d => path (X d)) B b c := by
  refine ⟨L,fun d _ => decreasing (X d),?_,p,g,fun d t => match_two (X d) (h d t) (v d t)⟩
  intro u j d t
  have cong {Y Z : WeierstrassCurve K} [Y.IsElliptic] [Z.IsElliptic] (e : Y=Z) : path Y=path Z := by subst Z;rfl
  exact cong (s u j d t)

#print axioms decreasing
#print axioms actual_data
end FourSelmer.Tower
