import ActualLabels

/-! From a list of short Y norm solutions for individual rows to a
single planar count. The correction is computed by adding
the two masks and multiplying their prime factors. -/
open Finset Real FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {n h : ℕ} {X Y C : ℝ} {Q : Finset ℕ} {y : Part (n+1) h}
  {w : Trace y} {e : Column y} {A l k : ℤ} {g : Gate Q l k} {T : ℕ → ℕ → ℂ}
  {b : Rows w g T Y}

structure YPoints (b : Rows w g T Y) (e : Column y) (X C : ℝ) where
  L : Rect
  A : ℤ
  r : Root g A
  z : ℕ → ℕ
  pt : ℕ → ℤ × ℤ
  par : ℕ → Column y
  hz : ∀ p ∈ w.S, z p ∈ Ioc 0 (ceiling h)
  hd : ∀ p ∈ w.S, b.corr e par p ∈ Ioc 0 (ceiling h)
  hl : l ≠ 0
  valid : (L.Y A).Valid X h C
  area : (L.H:ℝ) * L.J ≤ Y * cap h 81
  eq : ∀ p ∈ w.S, normZ A (pt p) = (b.m p:ℤ)*(z p)^2
  inside : ∀ p ∈ w.S, (L.Y A).inside (pt p)
  sign : ∀ p ∈ w.S, ∀ q ∈ Q, ¬ q ∣ z p → g.live p q →
    T p q = numerator q (r.δ q) (pt p) * jac q (b.mask (par p) p)

theorem YPoints.build (a : YPoints b e X C) (S : Scale X h Q)
    (hh : 1 ≤ h) (hy : 0 ≤ Y) (hne : w.S.Nonempty) : Nonempty (One w e Q X Y C) := by
  let key (p : ℕ) := (w.lab p,a.z p,b.corr e a.par p)
  let Γ := RowKey w.S key
  let sel : Γ → ℕ := RowKey.rep key
  have ok (i : Γ) : sel i ∈ w.S := (RowKey.ok key i).1
  let row : ℕ → Γ := RowKey.atP key hne
  have primes : ∀ q ∈ Q, Nat.Prime q := fun q hq => (S.pool _ hq).1
  let f (i : Γ) := a.L.yPanel a.r (mem_Ioc.mp (a.hz (sel i) (ok i))).1
    a.hl (b.corr e a.par (sel i)) (w.lab (sel i))
  have same (p : ℕ) (hp : p ∈ w.S) : w.lab (sel (row p)) = w.lab p ∧
      a.z (sel (row p)) = a.z p ∧ b.corr e a.par (sel (row p)) = b.corr e a.par p := by
    simpa only [key,Prod.mk.injEq] using RowKey.here key hne p hp
  refine Planar.one S row f a.pt b.size
    (fun i => den_le _ (a.hz (sel i) (ok i))) (fun _ => a.valid)
    (fun p hp => (same p hp).1) ?_ ?_
  · intro p hp
    obtain ⟨_,hz,hd⟩ := same p hp
    rw [b.remap e p hp]
    refine a.L.y_realizes a.r (mem_Ioc.mp (a.hz _ (ok (row p)))).1
      a.hl (b.corr e a.par (sel (row p))) primes _ (b.eq p hp)
      (b.fac p hp) e (a.par p) ?_ (a.pt p) ?_ (a.inside p hp) T ?_
    · rw [hd,Rows.corr,b.mask_eq _ p hp]
    · rw [hz,a.eq p hp]
    · rw [hz,← b.mask_eq _ p hp]; exact a.sign p hp
  · refine y_total hh hy b.labels_le (fun i => w.lab (sel i)) (fun i => a.z (sel i))
      (fun i => b.corr e a.par (sel i)) (fun i => in_labels (ok i))
      (fun i => a.hz _ (ok i)) (fun i => a.hd _ (ok i))
      (RowKey.separate key) (fun i => (f i).B.area) ?_
    intro i
    change (a.L.H:ℝ) * a.L.J / ((1:ℕ):ℝ) ≤ _
    rw [Nat.cast_one,div_one]
    exact a.area

#print axioms YPoints.build
end
end FourSelmer.NormGrid
