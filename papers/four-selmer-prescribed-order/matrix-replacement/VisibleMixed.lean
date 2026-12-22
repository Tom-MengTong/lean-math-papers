import LaterSigns

/-! Simultaneous comparison at two different affine rows. The mixed
block may use the residue of the base prime at the left endpoint
and the actual support of the right basis element. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {N n t U V p p' a b : ℕ} {m : List ℕ} {d d' : Frame (n+1)}

lemma embed_size (f : Fin a ↪o Fin N) (s : Finset (Fin N))
    (he : ∀ i, i ∈ Set.range f ↔ i ∈ s) : a = s.card := by
  have h : univ.image f = s := by
    ext i
    simpa [Set.mem_range] using he i
  rw [←h,card_image_of_injective _ f.injective,card_univ,Fintype.card_fin]

lemma same_dim {f : Fin a ↪o Fin N} {g : Fin b ↪o Fin N}
    (h : Set.range f = Set.range g) : a = b := by
  have hg (i : Fin N) : i ∈ Set.range g ↔ i ∈ univ.image g := by simp [Set.mem_range]
  exact (embed_size f _ fun i => by rw [h]; exact hg i).trans (embed_size g _ hg).symm

lemma same_emb {f g : Fin a ↪o Fin N} (h : Set.range f = Set.range g) : f = g := by
  have hc : (univ.image g).card = a := by
    rw [card_image_of_injective _ g.injective, card_univ, Fintype.card_fin]
  have hf : ∀ x, f x ∈ univ.image g := by
    intro x
    have he : f x ∈ Set.range g := h ▸ Set.mem_range_self x
    simpa [Set.mem_range] using he
  exact (orderEmbOfFin_unique' hc hf).trans
    (orderEmbOfFin_unique' hc (f:=g) fun x => mem_image_of_mem g (mem_univ x)).symm

abbrev CrossTable := List ℕ → ℕ → Finset ℕ → ℕ → Bit

def supportY (t U : ℕ) (m : List ℕ) (j : Fin (n+1)) :=
  primes m (completed t U m {atIndex (n+1) (piv t U m) j})

def MixedAt (c : CrossTable) (t p U : ℕ) (m : List ℕ) (d : Frame (n+1)) : Prop :=
  ∀ (x : Fin d.a) (y : Fin d.b),
    mixed d.B (Pi.basisFun Bit _ y) (Pi.basisFun Bit _ x) =
      c m (point t U m (d.left x)) (supportY t U m (d.right y))
        (p % point t U m (d.left x))

lemma EqualData.align (e : EqualData t p p' U V m)
    (a : Aligned t p U m d) (a' : Aligned t p' V m d') :
    Set.range d.left = Set.range d'.left ∧ Set.range d.right = Set.range d'.right := by
  constructor
  · ext i; rw [a.left,a'.left,e.W,e.pivots]
  · ext i; rw [a.right,a'.right,e.Y,e.pivots]

lemma EqualData.mixed_target (e : EqualData t p p' U V m) (a : Aligned t p U m d)
    (y : Fin d.b) : supportY t U m (d.right y) = supportY t V m (d.right y) := by
  have hr := (a.right _).mp (Set.mem_range_self y)
  rw [supportY,supportY,completed,completed,e.borrowed _ (singleton_subset_iff.mpr hr),e.pivots]

theorem EqualData.view {c : CrossTable} (e : EqualData t p p' U V m)
    (a : Aligned t p U m d) (a' : Aligned t p' V m d')
    (h : MixedAt c t p U m d) (h' : MixedAt c t p' V m d') : d.view = d'.view := by
  have hd := e.align a a'
  obtain ⟨a₁,b₁,i₁,j₁,B₁⟩ := d
  obtain ⟨a₂,b₂,i₂,j₂,B₂⟩ := d'
  change Set.range i₁ = Set.range i₂ ∧ Set.range j₁ = Set.range j₂ at hd
  obtain rfl := same_dim hd.1
  obtain rfl := same_dim hd.2
  obtain rfl := same_emb hd.1
  obtain rfl := same_emb hd.2
  suffices hm : mixed B₁ = mixed B₂ by simp [Frame.view,hm]
  apply (Pi.basisFun Bit (Fin b₁)).ext
  intro y
  apply (Pi.basisFun Bit (Fin a₁)).ext
  intro x
  have hx := (a.left _).mp (Set.mem_range_self x)
  have hu := e.pmod _ (entry_in (mem_range.mp (mem_filter.mp hx).1))
  refine (h x y).trans (Eq.trans ?_ (h' x y).symm)
  have hh := e.mixed_target a y
  dsimp only [point] at *
  rw [hu,hh,e.pivots]

#print axioms EqualData.view
end
end FourSelmer.Pick
