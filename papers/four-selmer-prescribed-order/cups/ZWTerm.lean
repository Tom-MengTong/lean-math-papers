import ZWCup
import ZVCompare

/-! The possible source-character ambiguity contributes the cup of
the two labels. A zero label cup suffices, including for overlapping
supports and dyadic places. -/
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open WeierstrassCurve CasselsRelations.Arith
namespace FourSelmer.Bridge
open Mixed Delta
variable {K : Type} [Field K] [CharZero K]
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K

def Carries (A : CharBit K) (a : Kˣ) : Prop :=
  ∀ g : G, Sees (K:=K) g (algebraMap K L a) (A.bit g)

omit [CharZero K] in
theorem carries_of_root {A : CharBit K} {a : Kˣ} {s : L} (m : Controlled A s)
    (h : s^2 = algebraMap K L a) : Carries A a :=
  fun g => ⟨s,h,m.act g⟩

variable {X : WeierstrassCurve K} [X.IsElliptic]
    {x y : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
    {A B : CharBit K} {T : X.TorsionCoeff 2} {nt : T ≠ 0}
    {a b l : Kˣ} {z : Lift x}
local notation "V" => X.TorsionCoeff 2

theorem test_sum (fixed : ∀ (g : G) (w : V), g • w = w)
    (nt : T ≠ 0) (x : Z1 G V) (g h : G) :
    test nt (x.val (g*h)) = test nt (x.val g) + test nt (x.val h) := by
  rw [(mem_Z1_iff.mp x.property).2,fixed,map_add,add_comm]

set_option maxHeartbeats 800000
theorem Compares.term_at (r : Compares z A nt (algebraMap K L l))
    (fixed : ∀ (g : G) (w : V), g • w = w)
    (p : ∀ g : G, y.val g = select T (B.bit g))
    (i : Carries A a) (j : Carries B b) (orth : brauer a b = 0) :
    ∃ f : Lift x, FromPoint f ∧ term y f z = brauer l b := by
  obtain ⟨f,t,d⟩ := r
  obtain ⟨u,_,w⟩ := scalar l
  let ψ (g : G) := test nt ((diff f z).val g)
  have k (g : G) (h : A.bit g = 0) : ψ g = BitHasse.label u g :=
    (d g h).unique (w g) ((map_ne_zero_iff _ (algebraMap K L).injective).mpr l.ne_zero)
  refine ⟨f,t,?_⟩
  rcases either A.bit ψ (BitHasse.label u) A.add (test_sum fixed nt _) (BitHasse.label_mul _) k with e|e
  · refine from_values nt (fun g => fixed g T) l b ?_ p j
    intro g
    change Sees (K:=K) g _ (ψ g)
    rw [e]
    exact w g
  have m (g : G) : Sees (K:=K) g (algebraMap K L ((a*l:Kˣ):K)) (ψ g) := by
    rw [e,Units.val_mul,map_mul]
    exact (i g).mul (w g)
  have h := from_values (x:=diff f z) nt (fun g => fixed g T) (a*l) b m p j
  rw [term,h,brauer,kummerBrauerClass_mul_left,←show brauer a b = kummerBrauerClass
    (-1:K) (.neg_one 0 (by decide)) a b from rfl,orth,zero_add]

#print axioms Compares.term_at
end FourSelmer.Bridge
