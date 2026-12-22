import NormAddress
/-! Explicit local formulas on all integer points. A forbidden
extension is zero on the entire group. The coefficient may only see
the address recovered from the norm. -/
open Finset FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {q p : ℕ} {Q : Finset ℕ} {A : ℤ} {D : Decoder}

def numerator (q : ℕ) (δ : ZMod q) (x : ℤ × ℤ) :=
  chi q ((plane q x).1 + δ*(plane q x).2)

lemma numerator_bound (q : ℕ) (δ : ZMod q) (x : ℤ × ℤ) : ‖numerator q δ x‖ ≤ 1 :=
  symbol_bound _ _

structure Rule (Q : Finset ℕ) (A : ℤ) (D : Decoder) where
  pass : ℕ → Prop
  δ : ∀ q, ZMod q
  coeff : ℕ → ℕ → ℂ
  bound : ∀ q ∈ Q, pass q → ∀ u, ‖coeff q u‖ ≤ 1
  clear : ∀ q ∈ Q, pass q → D.clear q
  ne : ∀ q ∈ Q, pass q → δ q ≠ 0
  sq : ∀ q ∈ Q, pass q → (δ q)^2 = (A : ZMod q)

namespace Rule
variable (r : Rule Q A D)
def addr (q : ℕ) (x : ℤ × ℤ) := D.address q (normZ A x)
def atRow (q p : ℕ) (x : ℤ × ℤ) : ℂ :=
  if r.pass q then r.coeff q (p%q) * numerator q (r.δ q) x else 0
def one (q : ℕ) (x : ℤ × ℤ) : ℂ :=
  if r.pass q then r.coeff q (addr (A:=A) (D:=D) q x) * numerator q (r.δ q) x else 0
def both (δ' : ∀ q, ZMod q) (q : ℕ) (x : Pt) :=
  r.one q x.1 * numerator q (δ' q) x.2

theorem at_point [Fact q.Prime] {x : ℤ × ℤ} (he : normZ A x = D.line p) :
    r.one q x = r.atRow q p x := by
  simp only [one,atRow,addr,he,Decoder.address_line]

variable {r}
lemma box {b : Box} (r : Rule Q b.A D) (hp : ∀ q ∈ Q, Nat.Prime q)
    (hcop : ∀ q ∈ Q, r.pass q → q.Coprime b.m) :
    b.Symbols Q (fun q x => r.one q (b.coord x)) (fun q x => D.address q (normZ b.A (b.coord x))) := by
  refine ⟨fun q hq => ?_⟩
  by_cases h : r.pass q
  · let hpq : Fact q.Prime := ⟨hp q hq⟩
    let d : Stamp Unit b.A q :=
      ⟨hpq,r.δ q,r.ne q hq h,r.sq q hq h,fun u _ => D.read q u,
        fun u _ => r.coeff q (D.read q u),fun _ _ => r.bound q hq h _⟩
    refine Or.inr ⟨hcop q hq h,d,fun x _ => ?_⟩
    have he := D.address_norm (r.clear q hq h) (b.coord x) b.A
    refine ⟨he,?_⟩
    simp only [one,ite_eq_left h,addr,he,numerator,ch_split]
    rfl
  · exact Or.inl fun x _ => by simp [one,h]

lemma quad {F : Quad} (r : Rule Q F.A D) (δ' : ∀ q, ZMod q)
    (hp : ∀ q ∈ Q, Nat.Prime q) (hcop : ∀ q ∈ Q, r.pass q → q.Coprime F.bad) :
    F.Symbols Q (r.both δ') (fun q x => D.address q (normZ F.A x.1)) := by
  refine ⟨fun q hq => ?_⟩
  by_cases h : r.pass q
  · let hpq : Fact q.Prime := ⟨hp q hq⟩
    let d : Stamp (Plane q) F.A q :=
      ⟨hpq,r.δ q,r.ne q hq h,r.sq q hq h,fun u _ => D.read q u,
        fun u z => r.coeff q (D.read q u) * splitChar (δ' q) z,
        fun _ _ => unit_mul (r.bound q hq h _) (splitChar_le _ _)⟩
    refine Or.inr ⟨hcop q hq h,d,fun x _ => ?_⟩
    have he := D.address_norm (r.clear q hq h) x.1 F.A
    refine ⟨he,?_⟩
    simp only [both,one,ite_eq_left h,addr,he,numerator,ch_split]
    exact mul_right_comm _ _ _
  · exact Or.inl fun x _ => by simp [both,one,h]

#print axioms box
#print axioms quad
end Rule
end
end FourSelmer.NormGrid
