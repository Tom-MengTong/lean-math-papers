import ActualSlots

/-! Interpret vectors of marked coordinates as the two positive
squarefree divisors in condition (L). No frequency or deletion occurs
in these definitions. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {n a t U p : ℕ} {m : List ℕ} {d : Frame (n+1)} {H : Finset ℕ}
  {i : Fin (n+1)} {u : Bits (Fin (n+1))} {e : Fin a ↪o Fin (n+1)}

def physical (H : Finset ℕ) (e : Fin a ↪o Fin (n+1)) (x : Bits (Fin a)) :=
  (univ.filter fun i => x i ≠ 0).image (atIndex (n+1) H ∘ e)

def wSupport (t U : ℕ) (m : List ℕ) (e : Fin a ↪o Fin (n+1)) (x : Bits (Fin a)) :=
  primes m (physical (piv t U m) e x)
def ySupport (t U : ℕ) (m : List ℕ) (e : Fin a ↪o Fin (n+1)) (x : Bits (Fin a)) :=
  primes m (completed t U m (physical (piv t U m) e x))

lemma source_positions (H : Finset ℕ) (hv : OnSide e i u) :
    physical H e (src e u) = chosenSet H u := by
  unfold physical chosenSet
  rw [←image_image]
  congr 1
  ext j
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨b,hb,rfl⟩; exact hb
  · intro hj
    obtain ⟨b,rfl⟩ := (hv j hj).2.1
    exact ⟨b,hj,rfl⟩

lemma basis_position (H : Finset ℕ) (e : Fin a ↪o Fin (n+1)) (b : Fin a) :
    physical H e (Pi.basisFun Bit _ b) = {atIndex (n+1) H (e b)} := by
  have he : univ.filter (fun x => Pi.basisFun Bit (Fin a) b x ≠ 0) = {b} := by
    ext x
    by_cases h : x = b <;> simp [Pi.basisFun_apply,Pi.single_apply,h]
  rw [physical,he,image_singleton,Function.comp_apply]

lemma basic_W (t U : ℕ) (m : List ℕ) (e : Fin a ↪o Fin (n+1)) (x : Fin a) :
    wSupport t U m e (Pi.basisFun Bit _ x) = {point t U m (e x)} := by
  rw [wSupport,basis_position,primes,image_singleton]; rfl

lemma basic_Y (t U : ℕ) (m : List ℕ) (e : Fin a ↪o Fin (n+1)) (x : Fin a) :
    ySupport t U m e (Pi.basisFun Bit _ x) =
    insert (point t U m (e x)) (extras t U m (e x)) := by
  rw [ySupport,basis_position,completed,primes,image_union,image_singleton,singleton_union]
  rfl

lemma Aligned.w_sub (a : Aligned t p U m d) (x : Bits (Fin d.a)) :
    physical (piv t U m) d.left x ⊆ positivePositions p m := by
  intro z hz
  obtain ⟨b,_,rfl⟩ := mem_image.mp hz
  exact (a.left _).mp (Set.mem_range_self b)

lemma Aligned.y_sub (a : Aligned t p U m d) (x : Bits (Fin d.b)) :
    physical (piv t U m) d.right x ⊆ free t U m := by
  intro z hz
  obtain ⟨b,_,rfl⟩ := mem_image.mp hz
  exact (a.right _).mp (Set.mem_range_self b)

lemma source_away (hv : OnSide e i u) {j : Fin a} (he : e j = i) : src e u j = 0 := by
  by_contra h
  exact (hv _ h).2.2.ne he.symm

#print axioms source_positions
#print axioms basic_Y
end
end FourSelmer.Pick
