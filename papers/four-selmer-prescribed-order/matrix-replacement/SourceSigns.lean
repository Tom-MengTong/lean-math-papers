import MovingCut
/-! The three possible shapes of the moving sign, after expansion of
the column. The W-only branch needs an additional congruence and a
swap bit. In the other two branches the affine numerator absorbs the
prescribed character. -/
open Finset FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {Q : Finset ℕ} {l k A B : ℤ} {p q z t m : ℕ}
  {g : Gate Q l k}

def extra (l k : ℤ) (u : ℕ) (s : Bool) (q a : ℕ) :=
  (if s then symbol q (l*a+k) else 1) * jac q u
lemma extra_le (l k : ℤ) (u : ℕ) (s : Bool) (q a : ℕ) :
    ‖extra l k u s q a‖ ≤ 1 := by
  refine unit_mul ?_ (jac_le _ _)
  split
  · exact symbol_bound _ _
  · simp

def wRule (r : Root g A) (hz : 0 < z) (hp : ∀ q ∈ Q, Nat.Prime q)
    (u : ℕ) (s : Bool) : Rule Q A (Decoder.W z hz) :=
  g.mulRule r _ (Gate.prime_safe hz g hp) u (extra l k u s) (extra_le _ _ _ _)

def yRule (r : Root g A) (hz : 0 < z) (hl : l ≠ 0) (D : ℕ) :
    Rule Q A ⟨l,k,z,hl,hz⟩ :=
  g.mulRule r _ g.slope 1 (fun q _ => jac q D) (fun _ _ => jac_le _ _)

def bothRule (r : Root g A) (hz : 0 < z) (hp : ∀ q ∈ Q, Nat.Prime q)
    (z' D : ℕ) : Rule Q A (Decoder.W z hz) :=
  g.mulRule r _ (Gate.prime_safe hz g hp) z' (fun q _ => jac q D) (fun _ _ => jac_le _ _)

lemma wSign (r : Root g A) (hz : 0 < z) (hp : ∀ q ∈ Q, Nat.Prime q)
    (hm : (m:ℤ) = l*p+k) (f : Factors m t) (e : Bits (Fin t)) (x : ℤ × ℤ)
    (T : ℕ → ℕ → ℂ) (hq : q ∈ Q) (hd : ¬ q ∣ z)
    (hn : g.live p q → T p q = numerator q (r.δ q) x) :
    (wRule r hz hp (small m (f.fac e)) (swap m (f.fac e))).atRow q p x =
      walsh e (f.col q) * g.mov T p q := by
  let hq' : Fact q.Prime := ⟨hp q hq⟩
  have hc (h : g.live p q) : m.Coprime q := ((Gate.good_cast hm).mp h.2).2
  refine (mul_one _).symm.trans (Gate.insert r (Gate.prime_safe hz g hp)
    (small m (f.fac e)) (extra l k _ (swap m (f.fac e))) (extra_le _ _ _ _) x 1 T _ hd ?_ ?_)
  · intro h
    exact (hp q hq).coprime_iff_not_dvd.mp
      ((hc h).of_dvd_left (small_dvd (f.dvd e))).symm
  · intro h
    rw [swap_expansion f e (hc h) hm,hn h,mul_one]
    rfl

lemma ySign (r : Root g A) (hz : 0 < z) (hl : l ≠ 0) (hp : ∀ q ∈ Q, Nat.Prime q)
    (hm : (m:ℤ) = l*p+k) (f : Factors m t) (e e' : Bits (Fin t)) (x : ℤ × ℤ)
    (T : ℕ → ℕ → ℂ) (hq : q ∈ Q) (hd : ¬ q ∣ z)
    (hn : g.live p q → T p q = numerator q (r.δ q) x * jac q (f.fac e')) :
    (yRule r hz hl (f.fac (e+e'))).atRow q p x = walsh e (f.col q) * g.mov T p q := by
  let hq' : Fact q.Prime := ⟨hp q hq⟩
  refine (mul_one _).symm.trans (Gate.insert (D:=⟨l,k,z,hl,hz⟩) r g.slope 1
    (fun u _ => jac u (f.fac (e+e'))) (fun _ _ => jac_le _ _) x 1 T _ hd
    (fun _ => (hp q hq).not_dvd_one) ?_)
  intro h
  rw [mul_one]
  exact corrected_sign ((Gate.good_cast hm).mp h.2).2 f e e' (hn h)

lemma bothSign {z' : ℕ} (r : Root g A) (s : Root g B) (hz : 0 < z)
    (hp : ∀ q ∈ Q, Nat.Prime q) (hm : (m:ℤ) = l*p+k) (f : Factors m t)
    (e e' : Bits (Fin t)) (x : Pt) (T U : ℕ → ℕ → ℂ) (hq : q ∈ Q) (hd : ¬ q ∣ z*z')
    (hn : g.live p q → T p q = numerator q (r.δ q) x.1)
    (hu : g.live p q → U p q = numerator q (s.δ q) x.2 * jac q (f.fac e')) :
    (bothRule r hz hp z' (f.fac (e+e'))).atRow q p x.1 * numerator q (s.δ q) x.2 =
      walsh e (f.col q) * g.mov (fun a b => T a b * U a b) p q := by
  let hq' : Fact q.Prime := ⟨hp q hq⟩
  refine Gate.insert r (Gate.prime_safe hz g hp) z'
    (fun u _ => jac u (f.fac (e+e'))) (fun _ _ => jac_le _ _) x.1 _ _ _
    (fun a => hd (dvd_mul_of_dvd_left a _)) (fun _ a => hd (dvd_mul_of_dvd_right a _)) ?_
  intro h
  have he := corrected_sign ((Gate.good_cast hm).mp h.2).2 f e e' (hu h)
  rw [hn h,mul_left_comm,he]
  ring

#print axioms wSign
#print axioms ySign
#print axioms bothSign
end
end FourSelmer.NormGrid
