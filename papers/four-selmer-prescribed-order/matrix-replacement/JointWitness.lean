import SourceSigns
import SelectedQuad

/-! No separate coprimality hypothesis on a word modulus. Every
nonzero word uses only allowed primes away from the two denominators. -/
open Finset FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
variable {Q : Finset ℕ} {l k A B : ℤ} {m p q t z z' : ℕ}
  {g : Gate Q l k} {Θ : Type}

namespace Gate
structure Clean (g : Gate Q l k) : Prop where
  prime : ∀ q ∈ Q, Nat.Prime q
  two : ∀ q ∈ Q, (2 : ZMod q) ≠ 0
  shift : ∀ q ∈ Q, g.allow q → (k : ZMod q) ≠ 0
end Gate

def surface (A B : ℤ) (l k : ℤ) (hl : l ≠ 0) (hz : 0 < z) (hz' : 0 < z')
    (P D : ℕ) : Dual := ⟨A,B,z,hz,⟨l,k,z',hl,hz'⟩,P,D⟩

lemma cop_surface (r : Root g A) (s : Root g B) (clean : g.Clean)
    (hl : l ≠ 0) (hz : 0 < z) (hz' : 0 < z') (P D : ℕ)
    (hq : q ∈ Q) (ha : g.allow q) (hu : ¬ q ∣ z) (hv : ¬ q ∣ z') :
    Nat.Coprime q (surface A B l k hl hz hz' P D).quad.bad := by
  let hp : Fact q.Prime := ⟨clean.prime q hq⟩
  have h2 := clean.two q hq
  have hk := clean.shift q hq ha
  have hL := g.slope q hq ha
  have hu' : (z:ZMod q) ≠ 0 := mt (CharP.cast_eq_zero_iff (ZMod q) q z).mp hu
  have hv' : (z':ZMod q) ≠ 0 := mt (CharP.cast_eq_zero_iff (ZMod q) q z').mp hv
  have hA : (A:ZMod q) ≠ 0 := (r.sq q hq ha) ▸ pow_ne_zero 2 (r.ne q hq ha)
  have hB : (B:ZMod q) ≠ 0 := (s.sq q hq ha) ▸ pow_ne_zero 2 (s.ne q hq ha)
  rw [hp.out.coprime_iff_not_dvd,Quad.bad, ← Int.natCast_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [surface,Dual.quad,h2,hk,hL,hA,hB,hu',hv']

def xyPanel (r : Root g A) (s : Root g B) (clean : g.Clean)
    (hl : l ≠ 0) (hz : 0 < z) (hz' : 0 < z') (P D d : ℕ) (v : Θ) : Spatial Θ Q where
  lab := v
  a := surface A B l k hl hz hz' P D
  r := bothRule r hz clean.prime z' d
  δ' := s.δ
  cop _ hq h := cop_surface r s clean hl hz hz' P D hq h.1 h.2.1 h.2.2
  clear _ _ h := h.2.2

theorem both_realizes (r : Root g A) (s : Root g B) (clean : g.Clean)
    (hl : l ≠ 0) (hz : 0 < z) (hz' : 0 < z') (P D d : ℕ) (v : Θ)
    (hm : (m:ℤ) = l*p+k) (f : Factors m t) (e e' : Bits (Fin t))
    (heD : d = f.fac (e+e')) (x : Pt)
    (h1 : normZ A x.1 = (p:ℤ)*z^2) (h2 : normZ B x.2 = (m:ℤ)*z'^2)
    (hb : x ∈ Quad.cube P)
    (T U : ℕ → ℕ → ℂ)
    (hn : ∀ q ∈ Q, ¬ q ∣ z → g.live p q → T p q = numerator q (r.δ q) x.1)
    (hu : ∀ q ∈ Q, ¬ q ∣ z' → g.live p q →
      U p q = numerator q (s.δ q) x.2 * jac q (f.fac e')) :
    (xyPanel r s clean hl hz hz' P D d v).Realizes p x
      (fun q => walsh e (f.col q) * g.mov (fun a b => T a b * U a b) p q) := by
  refine ⟨?_,?_,hb,?_⟩
  · change normZ A x.1 = (Decoder.W z hz).line p
    simp [Decoder.W,Decoder.line,h1]
  · change normZ B x.2 = (l*p+k)*z'^2
    rw [h2,hm]
  · intro q hq hd
    change (bothRule r hz clean.prime z' d).atRow q p x.1 * numerator q (s.δ q) x.2 = _
    change ¬ q ∣ z*z' at hd
    rw [heD]
    exact bothSign r s hz clean.prime hm f e e' x T U hq hd
      (hn q hq (fun h => hd (dvd_mul_of_dvd_left h _)))
      (hu q hq (fun h => hd (dvd_mul_of_dvd_right h _)))

#print axioms cop_surface
#print axioms both_realizes
end
end FourSelmer.NormGrid
