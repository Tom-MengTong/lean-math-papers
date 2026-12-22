import ActiveRoots

/-! Explicit fixed labels. Even storing the full padded tape for the
later entries uses at most 8 h^2 bits. No list of prime divisors of
the affine value, current bit, or mixed block has to be stored. -/
open Finset Real FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {h n : ℕ} {Q P : Finset ℕ} {r : List ℕ} {l k : ℤ} {y : Part (n+1) h}

abbrev Label (r : List ℕ) (y : Part (n+1) h) :=
  Fin (twist r) × (Fin r.length → Column y) × Tape (n+1)

lemma label_card (r : List ℕ) (y : Part (n+1) h) :
    Fintype.card (Label r y) =
      twist r * 2 ^ ((y.1.val+1)*r.length + ((n+1)+(n+1))*(n+1)) := by
  simp only [Label,Column,Tape,ArrayBits,Side,Bits,Bit,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_sum,ZMod.card,←pow_mul,←pow_add]

lemma label_le (H : Pool8 h Q) (hn : n+1 = 2*h) (hr : r ∈ tuples n Q)
    (y : Part (n+1) h) : (Fintype.card (Label r y):ℝ) ≤ cap h 170 := by
  have hN := ((mem_tuples _ _ _).mp hr).1
  have ht : y.1.val+1 ≤ h := le_trans y.1.isLt (Nat.sqrt_le_self _)
  have hw : (twist r:ℝ) ≤ cap h 160 :=
    deleted_size H hn hr (Subset.refl _)
  have he : (y.1.val+1)*r.length + ((n+1)+(n+1))*(n+1) ≤ 10*h^2 := by
    generalize y.1.val+1 = e at ht ⊢
    rw [hn]
    nlinarith [Nat.mul_le_mul ht (show r.length ≤ 2*h by omega)]
  have hp : (2:ℝ)^(10*h^2) ≤ cap h 10 := by
    have hu : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    apply (pow_le_pow_left₀ (by norm_num) hu _).trans_eq
    rw [←exp_nat_mul,cap]
    push_cast
    ring_nf
  rw [label_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (mul_le_mul hw ((pow_le_pow_right₀ (by norm_num) he).trans hp)
    (by positivity) (cap_pos _ _).le).trans_eq (by rw [cap_mul]; norm_num)

lemma label_count (H : Pool8 h Q) (hn : n+1 = 2*h) (hr : r ∈ tuples n Q)
    (S : Finset ℕ) (lab : ℕ → Label r y) : ((S.image lab).card:ℝ) ≤ cap h 171 := by
  exact (Nat.cast_le.mpr (card_le_univ _)).trans
    ((label_le H hn hr y).trans (cap_mono h (by norm_num)))

def makeLabel (l k : ℤ) (H : Pool8 h Q) (hr : r ∈ tuples n Q)
    (y : Part (n+1) h) (saved : ℕ → Tape (n+1)) (p : ℕ) : Label r y :=
  (⟨p % twist r,Nat.mod_lt _ (H.in_tuple hr).pos⟩,
    fun j => bitsAt (y.1.val+1) (affineValue l k p) (r.get j),saved p)

def Same (l k : ℤ) (t : ℕ) (m : List ℕ) (p p' : ℕ) :=
  ∀ s ∈ m, p%s = p'%s ∧
    bitsAt t (affineValue l k p) s = bitsAt t (affineValue l k p') s

theorem same_of_label {H : Pool8 h Q} {hr : r ∈ tuples n Q} {j : Fin (n+1)}
    {saved : ℕ → Tape (n+1)} {p p' q : ℕ}
    (he : makeLabel l k H hr y saved p = makeLabel l k H hr y saved p')
    (hm : p%q = p'%q)
    (hc : bitsAt (y.1.val+1) (affineValue l k p) q =
      bitsAt (y.1.val+1) (affineValue l k p') q) :
    Same l k (y.1.val+1) (putAt j (r,q)) p p' ∧ saved p = saved p' := by
  refine ⟨?_,congrArg (fun a : Label r y => a.2.2) he⟩
  intro s hs
  rcases List.mem_cons.mp ((insertion hr j q).mem_iff.mp hs) with rfl|hs
  · exact ⟨hm,hc⟩
  have hd : s ∣ twist r := dvd_prod_of_mem (fun i => i) (List.mem_toFinset.mpr hs)
  have ht : p % twist r = p' % twist r := congrArg (fun a : Label r y => a.1.val) he
  refine ⟨by rw [←Nat.mod_mod_of_dvd p hd,←Nat.mod_mod_of_dvd p' hd,ht],?_⟩
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hs
  exact congrArg (fun a : Label r y => a.2.1 ⟨i,hi⟩) he

#print axioms label_le
#print axioms same_of_label
end
end FourSelmer.NormGrid
