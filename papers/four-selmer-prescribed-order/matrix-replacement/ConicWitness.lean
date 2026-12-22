import SourceSigns
import SelectedBox

/-! Construct the actual one-source groups from fixed labels.
The congruence modulus in W is U/gcd(U,z). In Y it is one. -/
open Finset Real FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
variable {Q : Finset ℕ} {l k A : ℤ} {m p q t z u : ℕ}
  {g : Gate Q l k} {Θ : Type} {C X : ℝ} {h : ℕ}

structure Rect where
  a : ℤ
  c : ℤ
  H : ℕ
  J : ℕ

namespace Rect
variable (L : Rect)
def W (A : ℤ) (_hz : 0 < z) (hu : 0 < u) (hl : IsUnit (l:ZMod (clean u z))) (k : ℤ) : Box :=
  ⟨A,conicRes l k (clean u z) z hl,clean u z,⟨(clean_pos hu z).ne'⟩,L.a,L.c,L.H,L.J⟩
def Y (A : ℤ) : Box := ⟨A,0,1,inferInstance,L.a,L.c,L.H,L.J⟩

def wPanel (r : Root g A) (hz : 0 < z) (hu : 0 < u)
    (hl : IsUnit (l:ZMod (clean u z))) (s : Bool)
    (hp : ∀ q ∈ Q, Nat.Prime q) (v : Θ) : Planar Θ Q where
  lab := v
  B := L.W A hz hu hl k
  d := Decoder.W z hz
  r := wRule r hz hp u s
  prime q hq h := ((hp q hq).coprime_iff_not_dvd.mpr h.2.2).of_dvd_right (clean_dvd u z)

def yPanel (r : Root g A) (hz : 0 < z) (hl : l ≠ 0) (D : ℕ) (v : Θ) : Planar Θ Q where
  lab := v
  B := L.Y A
  d := ⟨l,k,z,hl,hz⟩
  r := yRule r hz hl D
  prime _ _ _ := Nat.coprime_one_right _

theorem w_realizes (r : Root g A) (hz : 0 < z) (hu : 0 < u)
    (hl : IsUnit (l:ZMod (clean u z))) (hk : IsUnit (k:ZMod (clean u z)))
    (s : Bool) (hp : ∀ q ∈ Q, Nat.Prime q) (v : Θ)
    (hm : (m:ℤ) = l*p+k) (f : Factors m t) (e : Bits (Fin t))
    (heu : u = small m (f.fac e)) (hes : s = swap m (f.fac e))
    (x : ℤ × ℤ) (heq : normZ A x = (p:ℤ)*z^2)
    (hb : (L.W A hz hu hl k).inside x)
    (T : ℕ → ℕ → ℂ) (hn : ∀ q ∈ Q, ¬q ∣ z → g.live p q → T p q = numerator q (r.δ q) x) :
    (L.wPanel r hz hu hl s hp v).Realizes p x
      (fun q => walsh e (f.col q) * g.mov T p q) := by
  have hd : u ∣ m := heu.symm ▸ small_dvd (f.dvd e)
  refine ⟨?_,hb,(w_clean hm hd f.free hz hl hk).2,?_⟩
  · change normZ A x = (Decoder.W z hz).line p
    simp [Decoder.W,Decoder.line,heq]
  · intro q hq hd
    change (wRule r hz hp u s).atRow q p x = _
    rw [heu,hes]
    exact wSign r hz hp hm f e x T hq hd (hn q hq hd)

theorem y_realizes (r : Root g A) (hz : 0 < z) (hl : l ≠ 0) (D : ℕ)
    (hp : ∀ q ∈ Q, Nat.Prime q) (v : Θ)
    (hm : (m:ℤ) = l*p+k) (f : Factors m t) (e e' : Bits (Fin t))
    (heD : D = f.fac (e+e')) (x : ℤ × ℤ) (heq : normZ A x = (m:ℤ)*z^2)
    (hb : (L.Y A).inside x)
    (T : ℕ → ℕ → ℂ) (hn : ∀ q ∈ Q, ¬q ∣ z → g.live p q →
      T p q = numerator q (r.δ q) x * jac q (f.fac e')) :
    (L.yPanel r hz hl D v).Realizes p x
      (fun q => walsh e (f.col q) * g.mov T p q) := by
  refine ⟨?_,hb,?_,?_⟩
  · change normZ A x = (l*p+k)*z^2
    rw [heq,hm]
  · exact @Subsingleton.elim (ZMod 1) _ _ _
  · intro q hq hd
    change (yRule r hz hl D).atRow q p x = _
    rw [heD]
    exact ySign r hz hl hp hm f e e' x T hq hd (hn q hq hd)

lemma y_valid (A : ℤ) (hx : 1 ≤ C*√X) (hw : √X ≤ C*L.H) (hj : √X ≤ C*L.J) :
    (L.Y A).Valid X h C := by
  refine ⟨odd_one,squarefree_one,?_,?_,?_,?_,hw,hj⟩
  · change IsUnit (A:ZMod 1)
    rw [Subsingleton.elim (A:ZMod 1) 1]; exact isUnit_one
  · change IsUnit ((0:ℤ):ZMod 1)
    rw [Subsingleton.elim ((0:ℤ):ZMod 1) 1]; exact isUnit_one
  · simpa only [Y,Nat.cast_one] using hx
  · simp [Y]

lemma w_valid (A : ℤ) (hz : 0 < z) (hu : 0 < u)
    (hl : IsUnit (l:ZMod (clean u z))) (hk : IsUnit (k:ZMod (clean u z)))
    (hA : IsUnit (A:ZMod (clean u z))) (hs : Squarefree u) (ho : Odd u)
    (hx : (u:ℝ) ≤ C*√X) (ht : (u.primeFactors.card : ℝ) ≤ √(h:ℝ))
    (hw : √X ≤ C*L.H) (hj : √X ≤ C*L.J) :
    (L.W A hz hu hl k).Valid X h C := by
  let _ : NeZero (clean u z) := ⟨(clean_pos hu z).ne'⟩
  have hd := clean_dvd u z
  refine ⟨?_,hs.squarefree_of_dvd hd,hA,conic_unit hl hk (clean_unit hs z),
    (Nat.cast_le.mpr (clean_small u z)).trans hx,
    (Nat.cast_le.mpr (card_le_card (Nat.primeFactors_mono hd hu.ne'))).trans ht,hw,hj⟩
  change Odd (clean u z)
  exact Nat.not_even_iff_odd.mp fun he => Nat.not_even_iff_odd.mpr ho (he.trans_dvd hd)

#print axioms w_realizes
#print axioms y_realizes
#print axioms w_valid
end Rect
end
end FourSelmer.NormGrid
