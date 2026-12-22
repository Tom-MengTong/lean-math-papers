import RegionQuad

/-! Arithmetic information before any column mask is chosen. The
fixed roots can depend on the source and row, and the root at the
moving prime is independent of the row. -/
open Finset Real FourSelmer.Replace FourSelmer.Short FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {n h j : ℕ} {X F : ℝ} {Q S : Finset ℕ} {y : Part (n+1) h}
  {w : Trace y} {e : Column y} {l k : ℤ} {g : Gate Q l k} {T : ℕ → ℕ → ℂ}
  {b : Rows w g T (F*X)} {m : ℕ → ℕ}

def onSet {α : Type} [Zero α] (S : Finset ℕ) (f : ∀ p, p ∈ S → α) (p : ℕ) : α :=
  if hp : p ∈ S then f p hp else 0

lemma onSet_eq {α : Type} [Zero α] (f : ∀ p, p ∈ S → α) (p : ℕ) (hp : p ∈ S) :
    onSet S f p = f p hp := dite_eq_left hp

structure Branch (g : Gate Q l k) (S : Finset ℕ) (m : ℕ → ℕ) (h : ℕ) where
  A : ℕ
  bound : (A:ℝ) ≤ cap h 160
  r : Root g A
  loc : ∀ p ∈ S, Local A (m p)
  split : ∀ q ∈ Q, g.allow q → ∀ s : ℕ, s.Prime → s ∣ 2*A → jac q s = 1

namespace Branch
variable (a : Branch g S m h)
def realizes (T : ℕ → ℕ → ℂ) : Prop :=
  ∀ p (hp : p ∈ S), ∀ q ∈ Q, g.live p q → T p q = value (a.loc p hp) (a.r.δ q)

lemma test {q p : ℕ} (hq : q ∈ Q) (ha : g.allow q)
    (ht : (2:ZMod q) ≠ 0) (hn : symbol q (-1) = 1) (hc : (m p : ZMod q) ≠ 0) :
    Test q a.A (m p) (a.r.δ q) :=
  ⟨by simpa using a.r.sq q hq ha,ht,hc,hn,a.split q hq ha⟩
end Branch

structure RowArithmetic (b : Rows w g T (F*X)) : Prop where
  hl : l ≠ 0
  hk : k ≠ 0
  hlb : (l.natAbs:ℝ) ≤ F
  hkb : (k.natAbs:ℝ) ≤ F*X
  prime : ∀ p ∈ w.S, p.Prime
  boundP : ∀ p ∈ w.S, (p:ℝ) ≤ F*X
  boundM : ∀ p ∈ w.S, (b.m p:ℝ) ≤ F*X
  few : ∀ p ∈ w.S, ((b.m p).primeFactors.card:ℝ) ≤ √(h:ℝ)
  odd : ∀ p ∈ w.S, Odd (b.m p)
  lc : ∀ p ∈ w.S, Nat.Coprime l.natAbs (b.m p)
  kc : ∀ p ∈ w.S, Nat.Coprime k.natAbs (b.m p)
  fresh : g.Clean
  neg : ∀ q ∈ Q, symbol q (-1) = 1

structure LeftRows (b : Rows w g T (F*X)) extends Branch g w.S id h where
  large : ∀ p ∈ w.S, 2*A ≤ p^2
  avoid : ∀ p ∈ w.S, A.Coprime (b.m p)

abbrev RightRows (b : Rows w g T (F*X)) := Branch g w.S b.m h

lemma cast_unit {m : ℕ} {a : ℤ} (hc : Nat.Coprime a.natAbs m) :
    IsUnit (a:ZMod m) := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [←Int.cast_natCast,Int.natCast_natAbs] at hu
  rcases le_total 0 a with h|h
  · rwa [abs_of_nonneg h] at hu
  · rw [abs_of_nonpos h,Int.cast_neg] at hu
    simpa using hu.neg

namespace RowArithmetic
variable (u : RowArithmetic b)
include u

lemma live {q p : ℕ} (hp : p ∈ w.S) (hq : q ∈ Q) (hs : g.live p q) :
    (p:ZMod q) ≠ 0 ∧ (b.m p:ZMod q) ≠ 0 := by
  have pq := u.fresh.prime q hq
  let _ : Fact q.Prime := ⟨pq⟩
  obtain ⟨h1,h2⟩ := (Gate.good_cast (q:=q) (b.eq p hp)).mp hs.2
  exact ⟨mt (CharP.cast_eq_zero_iff _ q p).mp (pq.coprime_iff_not_dvd.mp h1.symm),
    mt (CharP.cast_eq_zero_iff _ q (b.m p)).mp (pq.coprime_iff_not_dvd.mp h2.symm)⟩

lemma validW (r : Range X F h j) (a : LeftRows b) (e : Column y) (z p : ℕ)
    (hp : p ∈ w.S) (hz : 0 < z) (hl : IsUnit (l:ZMod (clean (b.U e p) z))) :
    ((region X F h).W a.A hz (b.upos e p hp) hl k).Valid X h F := by
  have h1 := b.udvd e p hp
  have h2 := (clean_dvd _ z).trans h1
  have hm := (b.fac p hp).free
  refine Rect.w_valid _ _ _ _ hl (cast_unit (Nat.Coprime.of_dvd_right h2 (u.kc p hp)))
    ?_ (hm.squarefree_of_dvd h1) ?_
    (r.div_le (b.usq e p hp) (u.boundM p hp)).1 ?_ r.fits.1 r.fits.2
  · rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.of_dvd_right h2 (a.avoid p hp))
  · exact Nat.not_even_iff_odd.mp fun h => Nat.not_even_iff_odd.mpr (u.odd p hp) (h.trans_dvd h1)
  · exact (Nat.cast_le.mpr (card_le_card (Nat.primeFactors_mono h1 hm.ne_zero))).trans
      (u.few p hp)

#print axioms validW
end RowArithmetic
end
end FourSelmer.NormGrid
