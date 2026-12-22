import RowBranch

/-! Choose solutions on the original rows and transfer the moving signs. -/
open Finset Real FourSelmer.Replace FourSelmer.Short FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {n h j : ℕ} {X F : ℝ} {Q S : Finset ℕ} {y : Part (n+1) h}
  {w : Trace y} {e : Column y} {l k : ℤ} {g : Gate Q l k} {T : ℕ → ℕ → ℂ}
  {b : Rows w g T (F*X)} {V : ℕ → ℕ → ℂ}

def left (a : LeftRows b) (p : ℕ) (hp : p ∈ w.S) :=
  Classical.choice (a.loc p hp).solution

def right (a : RightRows b) (e : Column y) (p : ℕ) (hp : p ∈ w.S) :=
  Classical.choice ((b.fac p hp).signed (a.loc p hp) e).solution

def par (a : RightRows b) (e : Column y) := onSet w.S fun p hp =>
  actualBit (a.loc p hp) (b.fac p hp) (right a e p hp).toReduced

lemma par_eq (a : RightRows b) (e : Column y) (p : ℕ) (hp : p ∈ w.S) :
    par a e p = actualBit (a.loc p hp) (b.fac p hp) (right a e p hp).toReduced :=
  onSet_eq _ _ hp

lemma par_bound (a : RightRows b) (hh : 1 ≤ h) (e : Column y) (p : ℕ) (hp : p ∈ w.S) :
    b.corr e (par a e) p ∈ Ioc 0 (ceiling h) := by
  rw [Rows.corr,b.mask_eq _ p hp,par_eq a e p hp]
  exact small_correction _ _ e (right a e p hp) hh a.bound

namespace RowArithmetic
variable (u : RowArithmetic b)
include u

lemma left_sign (a : LeftRows b) (hT : a.toBranch.realizes V)
    {p q : ℕ} (hp : p ∈ w.S) (hq : q ∈ Q) (hz : ¬q ∣ (left a p hp).z)
    (hs : g.live p q) :
    V p q = numerator q (a.r.δ q) ((left a p hp).x,(left a p hp).y) := by
  let _ : Fact q.Prime := ⟨u.fresh.prime _ hq⟩
  have he := a.toBranch.test (p:=p) hq hs.1 (u.fresh.two _ hq) (u.neg _ hq)
    (u.live hp hq hs).1
  exact (hT p hp q hq hs).trans (value_prime _ he (a.r.ne q hq hs.1)
    (left a p hp) (u.prime _ hp) (a.large _ hp) hz)

lemma right_sign (a : RightRows b) (hT : a.realizes V) (e : Column y)
    {p q : ℕ} (hp : p ∈ w.S) (hq : q ∈ Q) (hz : ¬q ∣ (right a e p hp).z)
    (hs : g.live p q) :
    V p q = numerator q (a.r.δ q) ((right a e p hp).x,(right a e p hp).y)
      * jac q (b.mask (par a e p) p) := by
  let _ : Fact q.Prime := ⟨u.fresh.prime _ hq⟩
  have he := a.test (p:=p) hq hs.1 (u.fresh.two _ hq) (u.neg _ hq)
    (u.live hp hq hs).2
  rw [b.mask_eq _ p hp,par_eq a e p hp]
  exact (hT p hp q hq hs).trans (value_mask _ he (a.r.ne q hq hs.1)
    (b.fac p hp) (right a e p hp).toReduced hz)

theorem singleW (r : Range X F h j) (a : LeftRows b) (hT : a.toBranch.realizes T)
    (e : Column y) : Nonempty (WPoints b e X F) := by
  let z := onSet w.S fun p hp => (left a p hp).z
  let pt := onSet w.S fun p hp => ((left a p hp).x,(left a p hp).y)
  have hz (p : ℕ) (hp : p ∈ w.S) : z p = (left a p hp).z := onSet_eq _ _ hp
  have hx (p : ℕ) (hp : p ∈ w.S) : pt p = ((left a p hp).x,(left a p hp).y) := onSet_eq _ _ hp
  have hd (p : ℕ) (hp : p ∈ w.S) : clean (b.U e p) (z p) ∣ b.m p :=
    (clean_dvd _ _).trans (b.udvd e p hp)
  refine ⟨⟨region X F h,a.A,a.r,j,r.cost,z,pt,?_,
    fun p hp => (r.div_le (b.usq e p hp) (u.boundM p hp)).2,
    fun p hp => cast_unit (Nat.Coprime.of_dvd_right (hd p hp) (u.lc p hp)),
    fun p hp => cast_unit (Nat.Coprime.of_dvd_right (hd p hp) (u.kc p hp)),
    fun p hp => u.validW r a e _ _ hp _ _,r.area,?_,?_,?_⟩⟩
  · intro p hp
    rw [hz p hp]
    exact small_factor r.hh (left a p hp).pos (left a p hp).zb a.bound
  · intro p hp
    rw [hx p hp,hz p hp]
    exact (left a p hp).eq
  · intro p hp
    rw [hx p hp]
    exact r.inside (left a p hp) a.bound (u.boundP p hp)
  · intro p hp q hq
    rw [hx p hp,hz p hp]
    exact u.left_sign a hT hp hq

theorem singleY (r : Range X F h j) (a : RightRows b) (hT : a.realizes T)
    (e : Column y) : Nonempty (YPoints b e X F) := by
  let z := onSet w.S fun p hp => (right a e p hp).z
  let pt := onSet w.S fun p hp => ((right a e p hp).x,(right a e p hp).y)
  have hz (p : ℕ) (hp : p ∈ w.S) : z p = (right a e p hp).z := onSet_eq _ _ hp
  have hx (p : ℕ) (hp : p ∈ w.S) : pt p = ((right a e p hp).x,(right a e p hp).y) :=
    onSet_eq _ _ hp
  refine ⟨⟨region X F h,a.A,a.r,z,pt,par a e,?_,par_bound a r.hh e,
    u.hl,r.validY _,r.area,?_,?_,?_⟩⟩
  · intro p hp
    rw [hz p hp]
    exact small_factor r.hh (right a e p hp).pos (right a e p hp).zb a.bound
  · intro p hp
    rw [hx p hp,hz p hp]
    exact (right a e p hp).eq
  · intro p hp
    rw [hx p hp]
    exact r.inside (right a e p hp) a.bound (u.boundM p hp)
  · intro p hp q hq
    rw [hx p hp,hz p hp]
    exact u.right_sign a hT e hp hq

#print axioms singleW
#print axioms singleY
end RowArithmetic
end
end FourSelmer.NormGrid
