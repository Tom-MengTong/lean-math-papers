import BranchWeights
import SourceBatches

/-! Select the integral point of a single source. The box is a
translated lattice rectangle, with the norm congruence only on its
integer points, without a primality condition. -/
open Finset Real FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {p q n h : ℕ} {X Y C : ℝ} {Q : Finset ℕ} {y : Part (n+1) h}
  {w : Trace y} {e : Column y} {Θ : Type}

namespace Box
variable (D : Box)
def inside (x : ℤ × ℤ) :=
  (D.a ≤ x.1 ∧ x.1 < D.a + D.H) ∧ (D.c ≤ x.2 ∧ x.2 < D.c + D.J)

def index (x : ℤ × ℤ) : ℕ × ℕ := ((x.1 - D.a).toNat,(x.2 - D.c).toNat)

lemma coord_index {x : ℤ × ℤ} (hx : D.inside x) : D.coord (D.index x) = x := by
  unfold inside at hx
  ext <;> simp only [coord,index] <;> omega

lemma select {x : ℤ × ℤ} (hx : D.inside x) (hc : (normZ D.A x : ZMod D.m) = D.b) :
    D.index x ∈ D.T := by
  rw [T,mem_filter,mem_product,mem_range,mem_range,D.coord_index hx,N_plane]
  exact ⟨by unfold inside at hx; unfold index; dsimp only; omega,hc⟩
end Box

structure Planar (Θ : Type) (Q : Finset ℕ) where
  lab : Θ
  B : Box
  d : Decoder
  r : Rule Q B.A d
  prime : ∀ q ∈ Q, r.pass q → Nat.Coprime q B.m

namespace Planar
variable (g : Planar Θ Q)
def coord (x : ℕ × ℕ) := normZ g.B.A (g.B.coord x)
def indexed (x : ℤ × ℤ) := g.B.index x
structure Realizes (p : ℕ) (x : ℤ × ℤ) (j : ℕ → ℂ) : Prop where
  eq : normZ g.B.A x = g.d.line p
  inBox : g.B.inside x
  mod : (g.d.line p : ZMod g.B.m) = (g.B.b : ZMod g.B.m)
  localSign : ∀ q ∈ Q, ¬ q ∣ g.d.z → g.r.atRow q p x = j q

variable {g} {x : ℤ × ℤ} {j : ℕ → ℂ}
lemma Realizes.at_norm (H : g.Realizes p x j) :
    g.coord (g.indexed x) = g.d.line p := by
  rw [coord,indexed,g.B.coord_index H.inBox,H.eq]
lemma Realizes.selected (H : g.Realizes p x j) : g.indexed x ∈ g.B.T :=
  g.B.select H.inBox (by rw [H.eq,H.mod])
lemma Realizes.sign (H : g.Realizes p x j) [Fact q.Prime] (hq : q ∈ Q)
    (hz : ¬ q ∣ g.d.z) : g.r.one q (g.B.coord (g.indexed x)) = j q := by
  rw [indexed,g.B.coord_index H.inBox,g.r.at_point H.eq,H.localSign _ hq hz]

def assemble {Γ : Type} [Fintype Γ] (w : Trace y) (row : ℕ → Γ)
    (f : Γ → Planar w.Θ Q) (pt : ℕ → ℤ × ℤ) : Batches w (ℕ × ℕ) where
  Γ := Γ
  row := row
  point p := (f (row p)).indexed (pt p)
  z i := (f i).d.z
  lab i := (f i).lab
  χ i q u := (f i).r.one q ((f i).B.coord u)
  addr i q u := (f i).d.address q ((f i).coord u)

theorem one {Γ : Type} [Fintype Γ] (S : Scale X h Q)
    (row : ℕ → Γ) (f : Γ → Planar w.Θ Q) (pt : ℕ → ℤ × ℤ)
    (hs : (w.S.card : ℝ) ≤ Y)
    (hz : ∀ i, ((f i).d.z : ℝ) ≤ exp (161*(h:ℝ)^2))
    (hb : ∀ i, (f i).B.Valid X h C)
    (hlab : ∀ p ∈ w.S, (f (row p)).lab = w.lab p)
    (hp : ∀ p ∈ w.S, (f (row p)).Realizes p (pt p) (twistSign w e p))
    (vol : (∑ i, (f i).B.area) * (2 * exp (√(h:ℝ))) ≤ Y * exp (425*(h:ℝ)^2)) :
    Nonempty (One w e Q X Y C) := by
  let b := assemble w row f pt
  have pp : ∀ q ∈ Q, Nat.Prime q := fun q hq => (S.pool q hq).1
  refine ⟨⟨b,⟨hs,fun p _ => ⟨(f (row p)).d.pos,hz _⟩,?_,hlab,?_,?_,?_⟩,
    fun i => (f i).B,fun p h => (hp p h).selected,hb,
    fun i => Rule.box (f i).r pp (f i).prime,vol⟩⟩
  · intro p h p' h' hr he
    change row p = row p' at hr
    have key (p : ℕ) (h : p ∈ w.S) : (f (row p)).d.recover
        ((f (row p)).coord (b.point p)) = p :=
      (congrArg (f (row p)).d.recover (hp p h).at_norm).trans ((f (row p)).d.recover_line p)
    have hk := key p h
    rw [hr,he,key p' h'] at hk
    exact hk.symm
  · intro p _ q hq hd
    have he : ¬ (f (row p)).r.pass q := fun v => ((f (row p)).r.clear q hq v).2 hd
    simp only [b,assemble,Rule.one,ite_eq_right he]
  · intro p h q hq _
    let _ : Fact q.Prime := ⟨pp _ hq⟩
    change (f (row p)).d.address q ((f (row p)).coord ((f (row p)).indexed (pt p))) = _
    rw [(hp p h).at_norm,Decoder.address_line]
  · intro p h q hq hd
    let _ : Fact q.Prime := ⟨pp _ hq⟩
    exact (hp p h).sign hq hd

#print axioms one
end Planar
end
end FourSelmer.NormGrid
