import ActualLabels

/-! From a list of short W norm solutions for individual rows to a
single planar count. The smaller complementary divisor and the
interchange bit are computed, not supplied as labels. -/
open Finset Real FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {n h : ℕ} {X Y C : ℝ} {Q : Finset ℕ} {y : Part (n+1) h}
  {w : Trace y} {e : Column y} {A l k : ℤ} {g : Gate Q l k} {T : ℕ → ℕ → ℂ}
  {b : Rows w g T Y}

structure WPoints (b : Rows w g T Y) (e : Column y) (X C : ℝ) where
  L : Rect
  A : ℤ
  r : Root g A
  j : ℕ
  cost : 1+(j:ℝ) ≤ cap h 2
  z : ℕ → ℕ
  pt : ℕ → ℤ × ℤ
  hz : ∀ p ∈ w.S, z p ∈ Ioc 0 (ceiling h)
  hu : ∀ p ∈ w.S, b.U e p ≤ 2^j
  hl : ∀ p ∈ w.S, IsUnit (l:ZMod (clean (b.U e p) (z p)))
  hk : ∀ p ∈ w.S, IsUnit (k:ZMod (clean (b.U e p) (z p)))
  valid : ∀ p (hp : p ∈ w.S), (L.W A (mem_Ioc.mp (hz p hp)).1
    (b.upos e p hp) (hl p hp) k).Valid X h C
  area : (L.H:ℝ) * L.J ≤ Y * cap h 81
  eq : ∀ p ∈ w.S, normZ A (pt p) = (p:ℤ)*(z p)^2
  inside : ∀ p ∈ w.S, (L.Y A).inside (pt p)
  sign : ∀ p ∈ w.S, ∀ q ∈ Q, ¬ q ∣ z p → g.live p q →
    T p q = numerator q (r.δ q) (pt p)

theorem WPoints.build (a : WPoints b e X C) (S : Scale X h Q)
    (hh : 1 ≤ h) (hy : 0 ≤ Y) (hne : w.S.Nonempty) : Nonempty (One w e Q X Y C) := by
  let key (p : ℕ) := (w.lab p,a.z p,b.U e p,b.sw e p)
  let Γ := RowKey w.S key
  let sel : Γ → ℕ := RowKey.rep key
  have ok (i : Γ) : sel i ∈ w.S := (RowKey.ok key i).1
  let row : ℕ → Γ := RowKey.atP key hne
  have primes : ∀ q ∈ Q, Nat.Prime q := fun q hq => (S.pool _ hq).1
  let f (i : Γ) := a.L.wPanel a.r (mem_Ioc.mp (a.hz (sel i) (ok i))).1
    (b.upos e _ (ok i)) (a.hl _ (ok i)) (b.sw e (sel i)) primes (w.lab (sel i))
  have same (p : ℕ) (hp : p ∈ w.S) : w.lab (sel (row p)) = w.lab p ∧
      a.z (sel (row p)) = a.z p ∧ b.U e (sel (row p)) = b.U e p ∧
      b.sw e (sel (row p)) = b.sw e p := by
    simpa only [key,Prod.mk.injEq] using RowKey.here key hne p hp
  refine Planar.one S row f a.pt b.size
    (fun i => den_le _ (a.hz (sel i) (ok i))) (fun i => a.valid _ (ok i))
    (fun p hp => (same p hp).1) ?_ ?_
  · intro p hp
    obtain ⟨_,hz,hu,hs⟩ := same p hp
    rw [b.remap e p hp]
    refine a.L.w_realizes a.r (mem_Ioc.mp (a.hz _ (ok (row p)))).1
      (b.upos e _ (ok (row p))) (a.hl _ (ok (row p))) (a.hk _ (ok (row p)))
      (b.sw e (sel (row p))) primes _ (b.eq p hp) (b.fac p hp) e ?_ ?_
      (a.pt p) ?_ (a.inside p hp) T ?_
    · rw [hu,Rows.U,b.mask_eq e p hp]
    · rw [hs,Rows.sw,b.mask_eq e p hp]
    · rw [hz,a.eq p hp]
    · rw [hz]; exact a.sign p hp
  · exact w_total hh hy b.labels_le a.cost (fun i => w.lab (sel i)) (fun i => a.z (sel i))
      (fun i => b.U e (sel i)) (fun i => b.sw e (sel i))
      (fun i => in_labels (ok i)) (fun i => a.hz _ (ok i))
      (fun i => mem_Ioc.mpr ⟨b.upos e _ (ok i),a.hu _ (ok i)⟩)
      (RowKey.separate key) (fun i => (f i).B.area)
      (fun i => div_le_div_of_nonneg_right a.area (Nat.cast_nonneg _))

#print axioms WPoints.build
end
end FourSelmer.NormGrid
