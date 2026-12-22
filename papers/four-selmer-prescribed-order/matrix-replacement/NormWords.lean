import WordModulus
import NormRotation

/-! A model on the full product of distinct letters. A second integer
pair can be carried as spectator. The density may tie the two norm
residues together, even for equal norm parameters. -/
open Finset FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
variable {X E Y : Type} {Q : Finset ℕ} {Z k R q : ℕ} {A : ℤ}

structure Stamp (Y : Type) (A : ℤ) (q : ℕ) where
  hp : Fact q.Prime
  δ : ZMod q
  ne : δ ≠ 0
  sq : δ^2 = (A:ZMod q)
  read : ZMod q → Y → ℕ
  coeff : ZMod q → Y → ℂ
  bounded : ∀ a y, ‖coeff a y‖ ≤ 1

namespace Stamp
variable (d : Stamp Y A q)
def sign (x : Plane q) (y : Y) : ℂ :=
  letI : Fact q.Prime := d.hp
  d.coeff (N A x) y * splitChar d.δ x

lemma le (x : Plane q) (y : Y) : ‖d.sign x y‖ ≤ 1 := by
  let : Fact q.Prime := d.hp
  unfold sign
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (splitChar_le _ _)).trans (d.bounded _ _)

def value (B : ℕ → ℕ → ℂ) (x : Plane R) (y : Y) :=
  B q (d.read (N A (reduce q x)) y) * d.sign (reduce q x) y

theorem flip {m : ℕ} (ho : q ≠ 2) (hc : q.Coprime m) (hr : R = q*m)
    (B : ℕ → ℕ → ℂ) :
    ∃ τ : Equiv.Perm (Plane R), (∀ x, N A (τ x) = N A x) ∧
      (∀ x y, d.value B (τ x) y = -d.value B x y) ∧
      ∀ l, l ∣ m → ∀ x, reduce l (τ x) = reduce l x := by
  let : Fact q.Prime := d.hp
  obtain ⟨τ,hn,ht,hl⟩ := rotation ho hc hr A d.δ d.ne d.sq
  have hd : q ∣ R := hr.symm ▸ dvd_mul_right _ _
  refine ⟨τ,hn,fun x y => ?_,hl⟩
  have he : N A (reduce q (τ x)) = N A (reduce q x) := by
    rw [←N_reduce hd,hn,N_reduce hd]
  simp only [value,sign,he,ht,mul_neg]
end Stamp

variable {s : Slot k → Q} {T : Finset X} {w : X → ℝ} {B : ℕ → ℕ → ℂ}
  {address : ℕ → X → ℕ} {χ : ℕ → X → ℂ} {b : E → ℝ} {D : ℝ}

theorem norm_words [Fintype E] [DecidableEq E] (hQ : Pool Z Q)
    (hs : hasSingleton s) (hB : ∀ q a, ‖B q a‖ ≤ 1)
    (π : X → E) (C : E ≃ Plane (prodQ s) × Y)
    (d : ∀ q ∈ letters s, Stamp Y A q)
    (addr : ∀ q (hq : q ∈ letters s), ∀ x ∈ T, address q x =
      (d q hq).read (N A (reduce q (C (π x)).1)) (C (π x)).2)
    (sign : ∀ q (hq : q ∈ letters s), ∀ x ∈ T, χ q x =
      (d q hq).sign (reduce q (C (π x)).1) (C (π x)).2)
    (inv : ∀ u v, N A (C u).1 = N A (C v).1 → (C u).2 = (C v).2 → b u = b v)
    (err : ∑ u, |fiberMass T w π u - b u| ≤ D) :
    residueModel s T w (fun q x => B q.val (address q.val x) * χ q.val x) D := by
  classical
  let ψ (q : Q) (u : E) : ℂ := if hq : q.val ∈ letters s then
    (d q.val hq).value B (C u).1 (C u).2 else 0
  refine ⟨E,inferInstance,inferInstance,π,b,ψ,?_,?_,?_,err⟩
  · intro x hx j
    dsimp only
    rw [addr _ (present s j) x hx,sign _ (present s j) x hx]
    simp only [ψ,dite_eq_left (present s j),Stamp.value]
  · intro q u
    by_cases hq : q.val ∈ letters s
    · simp only [ψ,dite_eq_left hq,Stamp.value,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hB _ _)).trans (Stamp.le _ _ _)
    · simp [ψ,hq]
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨m,hc,hr,hm⟩ := factor hQ s i
    have ho : (s i).val ≠ 2 := by
      have hh := (hQ _ (s i).property).2.1
      omega
    obtain ⟨τ,hn,ht,hl⟩ := (d _ (present s i)).flip ho hc hr B
    let e := C.trans ((τ.prodCongr (Equiv.refl Y)).trans C.symm)
    have he (u : E) : C (e u) = (τ (C u).1,(C u).2) := C.apply_symm_apply _
    refine ⟨i,e,hi,fun u => inv _ _ ?_ ?_,?_,?_⟩
    · rw [he]; exact hn _
    · rw [he]
    · intro u
      simp only [ψ,dite_eq_left (present s i),he,ht]
    · intro j hj u
      simp only [ψ,dite_eq_left (present s j),he,Stamp.value,hl _ (hm _ hj)]

#print axioms norm_words
end
end FourSelmer.NormGrid
