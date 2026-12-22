import ActualLabels

/-! Grouping the joint norm equations for the deleted-column step.
The analytic input concerns an individual integer quadric, without
pairing coefficients, Selmer labels, or Fourier weights. -/
open Finset Real FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {n h : ℕ} {X Y : ℝ} {Q : Finset ℕ} {y : Part (n+1) h}
  {w : Trace y} {e : Column y} {l k : ℤ} {g : Gate Q l k}
  {T U : ℕ → ℕ → ℂ} {b : Rows w g (fun p q => T p q * U p q) Y}

structure BothPoints (T U : ℕ → ℕ → ℂ) (b : Rows w g (fun p q => T p q * U p q) Y)
    (e : Column y) (X : ℝ) where
  A : ℕ
  B : ℕ
  hA : (A:ℝ) ≤ cap h 160
  hB : (B:ℝ) ≤ cap h 160
  r : Root g A
  s : Root g B
  hl : l ≠ 0
  fresh : g.Clean
  P : ℕ
  D : ℕ
  K : ℝ
  pos : 0 ≤ K
  hk : K ≤ cap h 1
  W : Pt → ℝ
  z : ℕ → ℕ
  z' : ℕ → ℕ
  pt : ℕ → Pt
  par : ℕ → Column y
  hz : ∀ p ∈ w.S, 0 < z p
  hz' : ∀ p ∈ w.S, 0 < z' p
  small : ∀ p ∈ w.S, (z p)^2 < 2*A
  small' : ∀ p ∈ w.S, (z' p)^2 < 2*B
  hd : ∀ p ∈ w.S, b.corr e par p ∈ Ioc 0 (ceiling h)
  eq : ∀ p ∈ w.S, normZ A (pt p).1 = (p:ℤ)*(z p)^2
  eq' : ∀ p ∈ w.S, normZ B (pt p).2 = (b.m p:ℤ)*(z' p)^2
  inside : ∀ p ∈ w.S, pt p ∈ Quad.cube P
  majorizes : ∀ p ∈ w.S, 1 ≤ W (pt p)
  sign : ∀ p ∈ w.S, ∀ q ∈ Q, ¬ q ∣ z p → g.live p q →
    T p q = numerator q (r.δ q) (pt p).1
  sign' : ∀ p ∈ w.S, ∀ q ∈ Q, ¬ q ∣ z' p → g.live p q →
    U p q = numerator q (s.δ q) (pt p).2 * jac q (b.mask (par p) p)
  estimate : ∀ p (hp : p ∈ w.S),
    let F := (surface A B l k hl (hz p hp) (hz' p hp) P D).quad
    F.Bounds X h ∧ (∀ x ∈ F.T, 0 ≤ W x) ∧ F.Size ∧ F.Common W K

theorem BothPoints.build (a : BothPoints T U b e X) (S : Scale X h Q)
    (hh : 1 ≤ h) (hy : X ≤ Y) (hne : w.S.Nonempty) : Nonempty (Two w e Q X Y) := by
  let key (p : ℕ) := (w.lab p,a.z p,a.z' p,b.corr e a.par p)
  let Γ := RowKey w.S key
  let sel : Γ → ℕ := RowKey.rep key
  have ok (i : Γ) : sel i ∈ w.S := (RowKey.ok key i).1
  let row : ℕ → Γ := RowKey.atP key hne
  let f (i : Γ) := xyPanel a.r a.s a.fresh a.hl (a.hz _ (ok i)) (a.hz' _ (ok i))
    a.P a.D (b.corr e a.par (sel i)) (w.lab (sel i))
  have same (p : ℕ) (hp : p ∈ w.S) : w.lab (sel (row p)) = w.lab p ∧
      a.z (sel (row p)) = a.z p ∧ a.z' (sel (row p)) = a.z' p ∧
      b.corr e a.par (sel (row p)) = b.corr e a.par p := by
    simpa only [key,Prod.mk.injEq] using RowKey.here key hne p hp
  have hc : (Fintype.card Γ:ℝ) ≤ cap h 414 :=
    group_count b.labels_le (fun i => w.lab (sel i)) (fun i => a.z (sel i))
      (fun i => a.z' (sel i)) (fun i => b.corr e a.par (sel i))
      (fun i => in_labels (ok i))
      (fun i => small_factor hh (a.hz _ (ok i)) (a.small _ (ok i)) a.hA)
      (fun i => small_factor hh (a.hz' _ (ok i)) (a.small' _ (ok i)) a.hB)
      (fun i => a.hd _ (ok i)) (RowKey.separate key)
  have cost := quad_total S hh hy a.pos a.hk hc (fun i => (f i).a.quad)
    (fun i => (a.estimate _ (ok i)).1)
  refine Spatial.two S a.pos row f a.pt (fun _ => a.W) b.size
    (fun i => den_pair hh (a.small _ (ok i)) (a.small' _ (ok i)) a.hA a.hB)
    ?_ (fun p hp => (same p hp).1) ?_ a.majorizes cost.1 cost.2
  · intro i
    obtain ⟨_,hn,hs,hm⟩ := a.estimate _ (ok i)
    exact ⟨hn,hs,hm⟩
  · intro p hp
    obtain ⟨_,hz,hz',hd⟩ := same p hp
    rw [b.remap e p hp]
    refine both_realizes a.r a.s a.fresh a.hl (a.hz _ (ok (row p))) (a.hz' _ (ok (row p)))
      a.P a.D (b.corr e a.par (sel (row p))) _ (b.eq p hp) (b.fac p hp)
      e (a.par p) ?_ (a.pt p) ?_ ?_ (a.inside p hp) T U ?_ ?_
    · rw [hd,Rows.corr,b.mask_eq _ p hp]
    · rw [hz,a.eq p hp]
    · rw [hz',a.eq' p hp]
    · rw [hz]; exact a.sign p hp
    · rw [hz',← b.mask_eq _ p hp]; exact a.sign' p hp

#print axioms BothPoints.build
end
end FourSelmer.NormGrid
