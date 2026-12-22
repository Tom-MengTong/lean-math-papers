import QuadTable
import ConicWords

/-! A single correlated quadric, with both local signs allowed to have
the same norm parameter. -/
open Finset Real FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
variable {Q : Finset ℕ} {q h k : ℕ} {K X : ℝ}

def Stamp.pull {Y Z : Type} {A : ℤ} (d : Stamp Y A q) (f : Z → Y) : Stamp Z A q where
  hp := d.hp
  δ := d.δ
  ne := d.ne
  sq := d.sq
  read m z := d.read m (f z)
  coeff m z := d.coeff m (f z)
  bounded _ _ := d.bounded _ _

namespace Quad
variable {F : Quad} {χ : ℕ → Pt → ℂ} {address : ℕ → Pt → ℕ}
  {w : Pt → ℝ}

structure Symbols (F : Quad) (Q : Finset ℕ) (χ : ℕ → Pt → ℂ)
    (address : ℕ → Pt → ℕ) : Prop where
  at_prime : ∀ q ∈ Q, (∀ u ∈ F.T, χ q u = 0) ∨
    (q.Coprime F.bad ∧ ∃ d : Stamp (Plane q) F.A q, ∀ u ∈ F.T,
      address q u = d.read (N F.A (plane q u.1)) (plane q u.2) ∧
      χ q u = d.sign (plane q u.1) (plane q u.2))

lemma Symbols.small (H : F.Symbols Q χ address) {q : ℕ} (hq : q ∈ Q)
    {x : Pt} (hx : x ∈ F.T) : ‖χ q x‖ ≤ 1 := by
  rcases H.at_prime q hq with H|⟨_,d,H⟩
  · simp [H x hx]
  · rw [(H x hx).2]; exact d.le _ _

theorem words (L : F.Common w K) (hK : 0 ≤ K) (S : Scale X h Q)
    (H : F.Symbols Q χ address) (hk : k = 40*h)
    (B : ℕ → ℕ → ℂ) (hB : ∀ q a, ‖B q a‖ ≤ 1)
    (s : Slot k → Q) (hs : hasSingleton s) :
    (∀ u ∈ F.T, ∃ j, χ (s j).val u = 0) ∨
      residueModel s F.T w (fun q u => B q.val (address q.val u) * χ q.val u)
        (F.target K X) := by
  classical
  by_cases hz : ∃ i, ∀ u ∈ F.T, χ (s i).val u = 0
  · obtain ⟨i,hi⟩ := hz
    exact Or.inl fun u hu => ⟨i,hi u hu⟩
  right
  have all (q : ℕ) (hq : q ∈ letters s) :=
    (H.at_prime q (sub s hq)).resolve_left (by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact fun he => hz ⟨i,he⟩)
  have hr : F.reg (prodQ s) := ⟨(S.pool.restrict (sub s)).sqfree,
    Nat.coprime_prod_left_iff.mpr fun q hq => (all q hq).1⟩
  have hl : (prodQ s:ℝ) ≤ X^(4/625:ℝ) := by
    have hkc : (k:ℝ) ≤ 40*h := by rw [hk]; push_cast; exact le_rfl
    exact (prod_rpow S.pool s S.large S.height hkc (by norm_num)).trans_eq (by norm_num)
  let _ : NeZero (prodQ s) := ⟨(S.pool.restrict (sub s)).pos.ne'⟩
  obtain ⟨H0,he⟩ := L.table hK hr (zero_le_one.trans S.large) hl
  choose d hd using fun q hq => (all q hq).2
  let D (q : ℕ) (hq : q ∈ letters s) :=
    (d q hq).pull (fun z : Plane (prodQ s) => reduce q z)
  have red (q : ℕ) (hq : q ∈ letters s) (x : ℤ × ℤ) :
      reduce q (plane (prodQ s) x) = plane q x :=
    reduce_plane (dvd_prod_of_mem (fun i => i) hq) x
  refine norm_words (A:=F.A) (χ:=χ) (address:=address) S.pool hs hB (resid (prodQ s))
    (Equiv.refl _) D ?_ ?_ ?_ he
  · intro q hq x hx
    simp only [Equiv.refl_apply,resid,D,Stamp.pull,red q hq]
    exact (hd q hq x hx).1
  · intro q hq x hx
    simp only [Equiv.refl_apply,resid,D,Stamp.sign,Stamp.pull,red q hq]
    exact (hd q hq x hx).2
  · intro u v hn hy
    change N F.A u.1 = N F.A v.1 at hn
    change u.2 = v.2 at hy
    simp only [pred,good,hn,hy]

#print axioms words
end Quad
end
end FourSelmer.NormGrid
