import DivisorBox

/-! Separate inadmissible extensions and tests of p and N from prime
symbols, before changing the norm solution. -/
open Finset FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {Q : Finset ℕ} {l k A : ℤ} {p q z t m : ℕ}

structure Gate (Q : Finset ℕ) (l k : ℤ) where
  allow : ℕ → Prop
  const : ℕ → ℂ
  bound : ∀ q ∈ Q, allow q → ‖const q‖ ≤ 1
  slope : ∀ q ∈ Q, allow q → (l : ZMod q) ≠ 0

structure Root (g : Gate Q l k) (A : ℤ) where
  δ : ∀ q, ZMod q
  ne : ∀ q ∈ Q, g.allow q → δ q ≠ 0
  sq : ∀ q ∈ Q, g.allow q → (δ q)^2 = (A : ZMod q)

namespace Gate
variable (g : Gate Q l k)
def good (l k : ℤ) (q a : ℕ) : Prop :=
  (a : ZMod q) ≠ 0 ∧ (l:ZMod q)*a+k ≠ 0
def live (p q : ℕ) : Prop := g.allow q ∧ good l k q (p%q)
def mov (T : ℕ → ℕ → ℂ) (p q : ℕ) :=
  if g.live p q then g.const q * T p q else 0

lemma mov_small {T : ℕ → ℕ → ℂ} (hq : q ∈ Q) (ht : g.live p q → ‖T p q‖ ≤ 1) :
    ‖g.mov T p q‖ ≤ 1 := by
  rw [mov]
  split
  · next h => exact unit_mul (g.bound q hq h.1) (ht h)
  · simp

variable {g}

lemma good_cast [Fact q.Prime] (hm : (m:ℤ) = l*p+k) :
    good l k q (p%q) ↔ p.Coprime q ∧ m.Coprime q := by
  have hp : ((p%q:ℕ) : ZMod q) = p := by rw [←ZMod.val_natCast q p,ZMod.natCast_zmod_val]
  have he : (m:ZMod q) = l*p+k := by rw [←Int.cast_natCast,hm]; push_cast; rfl
  have h' := (Fact.out : q.Prime)
  rw [good,hp,←he,Ne,Ne,CharP.cast_eq_zero_iff (ZMod q) q,CharP.cast_eq_zero_iff (ZMod q) q,
    Nat.coprime_comm,h'.coprime_iff_not_dvd,Nat.coprime_comm,h'.coprime_iff_not_dvd]

def mulRule (g : Gate Q l k) {A : ℤ} (root : Root g A) (D : Decoder)
    (safe : ∀ q ∈ Q, g.allow q → (D.l : ZMod q) ≠ 0)
    (u : ℕ) (J : ℕ → ℕ → ℂ) (hJ : ∀ q a, ‖J q a‖ ≤ 1) : Rule Q A D where
  pass q := g.allow q ∧ ¬ q ∣ D.z ∧ ¬ q ∣ u
  δ := root.δ
  coeff q a := if good l k q a then g.const q * J q a else 0
  bound := by
    intro q hq h a
    split
    · exact unit_mul (g.bound q hq h.1) (hJ q a)
    · simp
  clear q hq h := ⟨safe q hq h.1,h.2.1⟩
  ne q hq h := root.ne q hq h.1
  sq q hq h := root.sq q hq h.1

/-- A single identity for one or two sources. The last factor V is one
for one source and a second split sign for two. Only on allowed rows
do we ask for the arithmetic formula of the moving norm product. -/
lemma insert [Fact q.Prime] {D : Decoder} (root : Root g A)
    (safe : ∀ q ∈ Q, g.allow q → (D.l : ZMod q) ≠ 0)
    (u : ℕ) (J : ℕ → ℕ → ℂ) (hJ : ∀ q a, ‖J q a‖ ≤ 1)
    (x : ℤ × ℤ) (V : ℂ) (T : ℕ → ℕ → ℂ) (b : ℂ) (hz : ¬q ∣ D.z)
    (hu : g.live p q → ¬ q ∣ u)
    (hT : g.live p q → b * T p q = J q (p%q) * numerator q (root.δ q) x * V) :
    (g.mulRule root D safe u J hJ).atRow q p x * V = b * g.mov T p q := by
  by_cases h : g.live p q
  · simp only [Rule.atRow,mulRule,h.1,h.2,hz,hu h,and_self,not_false_eq_true,ite_true,
      mov,ite_eq_left h]
    rw [mul_left_comm b,hT h]
    ring
  · rw [mov,ite_eq_right h,mul_zero,Rule.atRow]
    by_cases ha : g.allow q
    · have hb : ¬ good l k q (p%q) := fun hg => h ⟨ha,hg⟩
      simp [mulRule,hb]
    · simp [mulRule,ha]

lemma prime_safe (hz : 0 < z) (g : Gate Q l k) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    ∀ q ∈ Q, g.allow q → ((Decoder.W z hz).l:ZMod q) ≠ 0 := by
  intro q hq _
  let _ : Fact q.Prime := ⟨hQ q hq⟩
  simp [Decoder.W]

#print axioms insert
#print axioms good_cast
end Gate
end
end FourSelmer.NormGrid
