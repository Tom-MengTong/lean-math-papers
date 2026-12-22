import NQLabel

/-! The signed squarefree box is a disjoint union of the local cells.
Its ordering cutoff is H/a, while the character height within a cell is n. -/
open Finset Real
noncomputable section
open scoped Classical
namespace FourSelmer.Sieve

variable {B H : ℕ}

lemma from_free (L : Level B) {s : Signed} (v : s ∈ sfBox H) :
    code B s ∈ cells B ∧
    s.2 / a (code B s) ∈ cluster B (code B s) (H/a (code B s)) ∧
    row (code B s) (s.2 / a (code B s)) = s := by
  obtain ⟨h,q⟩ := mem_filter.mp (mem_product.mp v).2
  obtain ⟨p,u⟩ := box_mem.mp h
  let k := s.2.gcd B
  have kd : k ∣ s.2 := Nat.gcd_dvd_left _ _
  have r : k*(s.2/k) = s.2 := Nat.mul_div_cancel' kd
  have t := Nat.coprime_div_gcd_of_squarefree (n:=B) q
  have w : Squarefree (s.2/k) := q.squarefree_of_dvd (Nat.div_dvd_of_dvd kd)
  refine ⟨index_mem.mpr ⟨⟨Nat.gcd_dvd_right _ _,L.pos.ne'⟩,label_hit L t⟩,
    cluster_mem.mpr ⟨⟨Nat.pos_of_ne_zero w.ne_zero, Nat.div_le_div_right u⟩,w,t,rfl⟩,?_⟩
  exact Prod.ext rfl r

lemma index_unique {i j : Index} {n m : ℕ} (hi : i ∈ cells B) (hj : j ∈ cells B)
    (x : n ∈ cluster B i (H/a i)) (y : m ∈ cluster B j (H/a j))
    (v : row i n = row j m) : i=j ∧ n=m := by
  have u := (recover hi x).1.symm.trans ((congrArg (code B) v).trans (recover hj y).1)
  subst j
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (row_pos hi) (congrArg Prod.snd v)⟩

theorem sum_cells (L : Level B) (H : ℕ) (f : Signed → ℝ) :
    ∑ s ∈ sfBox H, f s =
      ∑ i ∈ cells B, ∑ n ∈ cluster B i (H/a i), f (row i n) := by
  rw [sum_sigma' (σ:=fun _ : Index => ℕ)]
  symm
  apply sum_bij (fun x _ => row x.1 x.2)
  · intro x t
    exact row_free L (mem_sigma.mp t).1 (mem_sigma.mp t).2
  · rintro ⟨i,n⟩ u ⟨j,m⟩ v w
    obtain ⟨rfl,rfl⟩ := index_unique (mem_sigma.mp u).1 (mem_sigma.mp v).1
      (mem_sigma.mp u).2 (mem_sigma.mp v).2 w
    rfl
  · intro s v
    obtain ⟨x,y,z⟩ := from_free L v
    exact ⟨⟨code B s,s.2 / a (code B s)⟩,mem_sigma.mpr ⟨x,y⟩,z⟩
  intros;rfl

lemma card_cells (L : Level B) (H : ℕ) :
    ((sfBox H).card:ℝ) =
      ∑ i ∈ cells B, ((cluster B i (H/a i)).card:ℝ) := by
  simpa using sum_cells L H (fun _ => 1)

lemma test_cells (L : Level B) (H : ℕ) {α : Type} (f : Signed → α) (U : Set α) :
    Walk.count (sfBox H) f U =
      ∑ i ∈ cells B, Walk.count (cluster B i (H/a i)) (f ∘ row i) U :=
  sum_cells L H (fun s => if f s ∈ U then 1 else 0)

lemma size_sf (H : ℕ) :
    (H:ℝ)/2 ≤ ((sfBox H).card:ℝ) ∧ ((sfBox H).card:ℝ) ≤ 2*H := by
  have a : (free H).card ≤ H := (card_le_card
    (show free H ⊆ box H from filter_subset _ _)).trans_eq (card_box H)
  simp only [sfBox,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have v : ((free H).card:ℝ) ≤ H := by exact_mod_cast a
  constructor <;> linarith [free_lower H]

lemma cells_nonempty (L : Level B) : (cells B).Nonempty :=
  ⟨(true,1,key B 1),index_mem.mpr ⟨⟨one_dvd _,L.pos.ne'⟩,label_hit L (Nat.coprime_one_left _)⟩⟩

def mass (B : ℕ) := ∑ i ∈ cells B, weight B i

lemma mass_pos (L : Level B) : 0 < mass B :=
  sum_pos (fun _ t => weight_pos L t) (cells_nonempty L)

theorem cell_weight (L : Level B) {i : Index} (t : i ∈ cells B) (H : ℕ) :
    |((cluster B i (H/a i)).card:ℝ) - coefficient B H * H * weight B i|
      ≤ ((↑(4*B:ℕ):ℝ)+1)*√(H:ℝ) :=
  estimate (residue_rule L (units i)) H (row_pos t)

#print axioms sum_cells
#print axioms cell_weight
#print axioms mass_pos
end FourSelmer.Sieve
