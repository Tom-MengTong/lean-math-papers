import SelectedBox

/-! Simultaneous selection. Two separate identities at the prime
imply membership of the actual four-variable surface. The first
norm alone is sufficient to recover the prime. -/
open Finset Real FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {p q n h : ℕ} {X Y K : ℝ} {Q : Finset ℕ} {y : Part (n+1) h}
  {w : Trace y} {e : Column y} {Θ : Type}

structure Dual where
  A : ℤ
  B : ℤ
  z : ℕ
  hz : 0 < z
  second : Decoder
  P : ℕ
  D : ℕ

namespace Dual
variable (g : Dual)
def fst := Decoder.W g.z g.hz
def den := g.z*g.second.z
def quad : Quad where
  A := g.A
  B := g.B
  c := -g.second.l*g.second.z^2
  d := g.z^2
  b := g.second.k*g.z^2*g.second.z^2
  P := g.P
  D := g.D

theorem surface (x : Pt) (p : ℕ) (h1 : normZ g.A x.1 = g.fst.line p)
    (h2 : normZ g.B x.2 = g.second.line p) : g.quad.value x = g.quad.b := by
  simp only [Quad.value,quad,h1,h2,fst,Decoder.W,Decoder.line]
  ring

theorem select (x : Pt) (p : ℕ) (h1 : normZ g.A x.1 = g.fst.line p)
    (h2 : normZ g.B x.2 = g.second.line p) (hb : x ∈ Quad.cube g.P) :
    x ∈ g.quad.T := mem_filter.mpr ⟨hb,g.surface x p h1 h2⟩

lemma positive : 0 < g.den := Nat.mul_pos g.hz g.second.pos
end Dual

structure Spatial (Θ : Type) (Q : Finset ℕ) where
  lab : Θ
  a : Dual
  r : Rule Q a.A a.fst
  δ' : ∀ q, ZMod q
  cop : ∀ q ∈ Q, r.pass q → Nat.Coprime q a.quad.bad
  clear : ∀ q ∈ Q, r.pass q → ¬ q ∣ a.second.z

namespace Spatial
variable (g : Spatial Θ Q)

structure Realizes (p : ℕ) (x : Pt) (j : ℕ → ℂ) : Prop where
  h1 : normZ g.a.A x.1 = g.a.fst.line p
  h2 : normZ g.a.B x.2 = g.a.second.line p
  cube : x ∈ Quad.cube g.a.P
  localSign : ∀ q ∈ Q, ¬ q ∣ g.a.den →
    g.r.atRow q p x.1 * numerator q (g.δ' q) x.2 = j q

variable {g} {x : Pt} {j : ℕ → ℂ}

lemma Realizes.selected (H : g.Realizes p x j) : x ∈ g.a.quad.T :=
  g.a.select x p H.h1 H.h2 H.cube
lemma Realizes.sign (H : g.Realizes p x j) [Fact q.Prime] (hq : q ∈ Q)
    (hz : ¬ q ∣ g.a.den) : g.r.both g.δ' q x = j q := by
  rw [Rule.both,g.r.at_point H.h1,H.localSign _ hq hz]

def assemble {Γ : Type} [Fintype Γ] (w : Trace y) (row : ℕ → Γ)
    (f : Γ → Spatial w.Θ Q) (pt : ℕ → Pt) : Batches w Pt where
  Γ := Γ
  row := row
  point := pt
  z i := (f i).a.den
  lab i := (f i).lab
  χ i := (f i).r.both (f i).δ'
  addr i q u := (f i).a.fst.address q (normZ (f i).a.A u.1)

structure Major (g : Spatial Θ Q) (W : Pt → ℝ) (K : ℝ) : Prop where
  nonneg : ∀ x ∈ g.a.quad.T, 0 ≤ W x
  size : g.a.quad.Size
  common : g.a.quad.Common W K

theorem two {Γ : Type} [Fintype Γ] (S : Scale X h Q) (hk : 0 ≤ K)
    (row : ℕ → Γ) (f : Γ → Spatial w.Θ Q) (pt : ℕ → Pt) (W : Γ → Pt → ℝ)
    (hs : (w.S.card : ℝ) ≤ Y)
    (hz : ∀ i, ((f i).a.den : ℝ) ≤ exp (161*(h:ℝ)^2))
    (hb : ∀ i, (f i).Major (W i) K)
    (hlab : ∀ p ∈ w.S, (f (row p)).lab = w.lab p)
    (hp : ∀ p ∈ w.S, (f (row p)).Realizes p (pt p) (twistSign w e p))
    (hm : ∀ p ∈ w.S, 1 ≤ W (row p) (pt p))
    (vol : (∑ i, ((f i).a.quad.main K + (f i).a.quad.err K 1)) ≤ Y * exp (1700*(h:ℝ)^2))
    (tot : (∑ i, (f i).a.quad.target K X) ≤ Y * exp (1700*(h:ℝ)^2) * X^(-(19/100):ℝ)) :
    Nonempty (Two w e Q X Y) := by
  let b := assemble w row f pt
  have pp : ∀ q ∈ Q, Nat.Prime q := fun q hq => (S.pool q hq).1
  refine ⟨⟨b,⟨hs,fun p _ => ⟨(f (row p)).a.positive,hz _⟩,?_,hlab,?_,?_,?_⟩,
    fun i => (f i).a.quad,W,K,hk,fun p h => (hp p h).selected,hm,
    fun i => (hb i).nonneg,fun i => (hb i).size,
    fun i => Rule.quad (F:=(f i).a.quad) (f i).r (f i).δ' pp (f i).cop,
    fun i => (hb i).common, vol,tot⟩⟩
  · intro p h p' h' hr he
    change row p = row p' at hr
    change pt p = pt p' at he
    have a := (hp p h).h1
    rw [hr,he,(hp p' h').h1] at a
    exact (f (row p')).a.fst.injective a.symm
  · intro p _ q hq hd
    have he : ¬ (f (row p)).r.pass q := by
      intro v
      rcases (pp q hq).dvd_mul.mp (show q ∣ (f (row p)).a.z*(f (row p)).a.second.z from hd)
        with h1|h2
      · exact ((f (row p)).r.clear q hq v).2 h1
      · exact (f (row p)).clear q hq v h2
    simp only [b,assemble,Rule.both,Rule.one,ite_eq_right he,zero_mul]
  · intro p h q hq _
    let _ : Fact q.Prime := ⟨pp _ hq⟩
    change (f (row p)).a.fst.address q (normZ (f (row p)).a.A (pt p).1) = _
    rw [(hp p h).h1,Decoder.address_line]
  · intro p h q hq hd
    let _ : Fact q.Prime := ⟨pp _ hq⟩
    exact (hp p h).sign hq hd

#print axioms Dual.surface
#print axioms two
end Spatial
end
end FourSelmer.NormGrid
