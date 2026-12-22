import NQClasses

/-! The finite local partition is indexed by sign, the old part a
of the squarefree representative, and the unit label. -/
open Finset
noncomputable section
open scoped Classical
namespace FourSelmer.Sieve

abbrev Signed := Bool × ℕ
abbrev Index := Bool × ℕ × Label

def labels (B : ℕ) := ((box (4*B)).filter (fun n => n.Coprime B)).image (key B)
def cells (B : ℕ) : Finset Index := univ ×ˢ B.divisors ×ˢ labels B
def a (i : Index) := i.2.1
def units (i : Index) := i.2.2
def row (i : Index) (n : ℕ) : Signed := (i.1,a i*n)
def cluster (B : ℕ) (i : Index) (Y : ℕ) := sift (hit B (units i)) Y
def weight (B : ℕ) (i : Index) := density (4*B) (hit B (units i))/a i
def sfBox (H : ℕ) : Finset Signed := univ ×ˢ free H
def signedBox (H : ℕ) : Finset Signed := univ ×ˢ box H
def code (B : ℕ) (s : Signed) : Index :=
  (s.1,s.2.gcd B, key B (s.2 / (s.2.gcd B)))

variable {B : ℕ} {i : Index} {n H : ℕ}

lemma index_mem : i ∈ cells B ↔ (a i ∣ B ∧ B ≠ 0) ∧ units i ∈ labels B := by
  simp [cells,a,units,Nat.mem_divisors]

lemma row_pos (t : i ∈ cells B) : 0 < a i :=
  Nat.pos_of_dvd_of_pos (index_mem.mp t).1.1 (Nat.pos_of_ne_zero (index_mem.mp t).1.2)

lemma old_bound (t : i ∈ cells B) : a i ≤ B :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (index_mem.mp t).1.2) (index_mem.mp t).1.1

lemma weight_nn (B : ℕ) (i : Index) : 0 ≤ weight B i :=
  div_nonneg (density_bounds _ _).1 (Nat.cast_nonneg _)

lemma label_hit (L : Level B) (t : n.Coprime B) : key B n ∈ labels B := by
  let r := n % (4*B)
  have z : r ≡ n [MOD 4*B] := Nat.mod_mod _ _
  have b : r.Coprime B :=
    (Nat.coprime_iff_gcd_eq_one.mpr ((z.of_dvd (dvd_mul_left B 4)).gcd_eq.trans t))
  have p : 0 < r := by
    by_contra! e
    have w : B=1 := by simpa [show r=0 by omega] using b
    have := L.even
    omega
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨box_mem.mpr ⟨p,(Nat.mod_lt n L.modulus).le⟩,b⟩,
    key_congr L z⟩

lemma weight_pos (L : Level B) (t : i ∈ cells B) : 0 < weight B i := by
  obtain ⟨n,h,v⟩ := mem_image.mp (index_mem.mp t).2
  have u : hit B (units i) n := ⟨(mem_filter.mp h).2,v⟩
  have s : 0 < block (hit B (units i)) (4*B) := by
    rw [block_sum]
    exact sum_pos' (fun _ _ => by split <;> norm_num)
      ⟨n,(mem_filter.mp h).1,by rw [ite_eq_left u];norm_num⟩
  exact div_pos (div_pos s (by exact_mod_cast L.modulus)) (by exact_mod_cast row_pos t)

lemma cluster_mem : n ∈ cluster B i H ↔
    (0<n ∧ n ≤ H) ∧ Squarefree n ∧ n.Coprime B ∧ key B n=units i := by
  rw [cluster,sift_mem,box_mem,hit]

lemma recover (t : i ∈ cells B) (d : n ∈ cluster B i H) :
    code B (row i n) = i ∧ (row i n).2 / a i = n := by
  obtain ⟨_,_,u,v⟩ := cluster_mem.mp d
  have y := (u.gcd_mul_right_cancel (a i)).trans (Nat.gcd_eq_left (index_mem.mp t).1.1)
  have g := Nat.mul_div_cancel_left n (row_pos t)
  constructor
  · simp only [code,row,y,g,v]
    rfl
  exact g

lemma row_free (L : Level B) (t : i ∈ cells B) (d : n ∈ cluster B i (H/a i)) :
    row i n ∈ sfBox H := by
  obtain ⟨⟨p,h⟩,s,u,_⟩ := cluster_mem.mp d
  have g := (index_mem.mp t).1.1
  have z : Squarefree (a i*n) := Nat.squarefree_mul_iff.mpr
    ⟨(u.of_dvd_right g).symm,L.sf.squarefree_of_dvd g,s⟩
  exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨box_mem.mpr
    ⟨mul_pos (row_pos t) p,by change a i*n ≤ H;rw [mul_comm];exact Nat.mul_le_of_le_div _ _ _ h⟩,z⟩⟩

#print axioms label_hit
#print axioms weight_pos
#print axioms recover
end FourSelmer.Sieve
