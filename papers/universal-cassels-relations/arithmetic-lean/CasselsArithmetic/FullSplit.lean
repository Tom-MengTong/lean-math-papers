module

public import CasselsArithmetic.NormData
public import CasselsArithmetic.FrameTest

@[expose] public section
/-! At every split twist prime we may quantify over all local
points in place of the two explicit witnesses. No local duality
or index formula is required for this scalar assertion. -/
namespace CasselsRelations.Arith
open WeierstrassCurve Primes CasselsRelations.Frame Classical
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {a b : ℚ} [(model a b).IsElliptic]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖

def represented (a b : ℚ) [(model a b).IsElliptic] (z : ScalarH R) : Prop :=
  ∃ P : ((model a b)⁄R).toAffine.Point, project P = z

theorem selected (odd : 2 < p) {u : R} (hu : u^2 + (a:R)*u + (b:R) = 0)
    (ha : ‖(a:R)‖ ≤ δ) (hb : ‖(b:R)‖ = δ^2) (sq : IsSquare (b:R))
    (z : Rˣ) (bit : F) (hz : ‖(z:R)‖ = if bit = 0 then 1 else δ) :
    represented a b (value z) ↔ value z = if bit = 0 then 0 else project (pointAt hu) := by
  obtain ⟨nu,_,line⟩ := image_line odd hu ha hb sq
  rw [represented,line]
  by_cases e : bit = 0
  · rw [ite_eq_left e] at hz ⊢
    obtain ⟨t,et,pt⟩ := project_root hu (norm_pos_iff.mp (by rw [nu]; exact uniformizer_pos))
    rw [pt,value_eq_square]
    exact or_iff_left (no_square_norm (by rw [norm_mul,hz,et,nu,one_mul]))
  · rw [ite_eq_right e] at hz ⊢
    rw [value_zero_iff]
    exact or_iff_right (no_square_norm hz)
end

variable {D : ℕ} {r : Row} {J : Type} [Fintype J] {q g : J → ℕ}

def splitImage (h : Good r D) (q : J → ℕ) (w : J → F) (a c : F) : Prop :=
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  ∀ (i : J) [Fact (q i).Prime],
    ∃ v : ℚ_[q i]ˣ, (v : ℚ_[q i]) = scalar q a 0 w ∧
      if c = 0 then represented (-2*coeffA r D) (coeffT r D) (value v)
      else represented (coeffA r D) (coeffB r D) (value v)

theorem split_image_iff (h : Good r D) (s : SplitData D q g) (away : ∀ i, Away r (q i))
    (w : J → F) (a c : F) : splitImage h q w a c ↔ pointTests h q w a c := by
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  unfold splitImage pointTests
  refine forall_congr' fun i => forall_congr' fun inst => ?_
  let _ : Fact (q i).Prime := inst
  obtain ⟨ha,ha',hb,hb'⟩ := norm_coefficients (s.large i) s.sf (s.dv i) (away i)
  have odd : 2 < q i := by have := s.large i;omega
  have cast (u : ℤ_[q i]) (e : u^2 = 5) : (u : ℚ_[q i])^2 = 5 := by
    rw [← PadicInt.coe_pow,e]
    simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := q i) 5
  have eq (v : ℚ_[q i]ˣ) (ev : (v : ℚ_[q i]) = scalar q a 0 w)
      (u : ℤ_[q i]) (hu : u^2 = 5) :
      (if c = 0 then represented (-2*coeffA r D) (coeffT r D) (value v)
       else represented (coeffA r D) (coeffB r D) (value v)) ↔
      value v = if w i = 0 then 0 else
        if c = 0 then project (pointAt (target_root r D _ (cast u hu)))
        else project (pointAt (source_root r D _ (cast u hu))) := by
    obtain ⟨sq,sq'⟩ := square_coefficients r D (cast u hu)
    by_cases e : c = 0
    · simp only [e,ite_true]
      exact selected odd (target_root r D _ (cast u hu)) ha' hb' sq' v _ (ev.symm ▸ s.norm_rep w a i)
    · simp only [e,ite_false]
      exact selected odd (source_root r D _ (cast u hu)) ha hb sq v _ (ev.symm ▸ s.norm_rep w a i)
  constructor
  · rintro ⟨v,ev,hv⟩ u hu
    exact ⟨v,ev,(eq v ev u hu).mp hv⟩
  · intro f
    obtain ⟨u,hu,_⟩ := s.lift_root i
    obtain ⟨v,ev,hv⟩ := f u hu
    exact ⟨v,ev,(eq v ev u hu).mpr hv⟩

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {f : Site n I → ℕ}

/-- The old modulus need only contain the prime support, once each. -/
def covered (o : Old I) (r : Row) : Prop :=
  ∀ p : ℕ, p.Prime → (p ∣ r.W.natAbs ∨ p ∣ r.N.natAbs) → p ∣ o.M

theorem covered.away (e : covered o r) (s : Aligned o L f D) (i : Site n I) : Away r (f i) := by
  have pr := s.system.prime i (Finset.mem_univ _)
  have nd := pr.coprime_iff_not_dvd.mp (s.system.cop i (Finset.mem_univ _))
  exact ⟨pr.coprime_iff_not_dvd.mpr (fun a => nd (e _ pr (Or.inl a))),
    pr.coprime_iff_not_dvd.mpr (fun a => nd (e _ pr (Or.inr a)))⟩

theorem split_matrix (h : Good r D) (s : Aligned o L f D) (e : covered o r) (w : Column n I) :
    (splitImage h f w 0 0 ↔ ∃ v : Vec n, w = embed L (v,0)) ∧
    (splitImage h f w (dot (eps ∘ f) w) 1 ↔ ∃ k : Vec n, w = embed L (0,k)) := by
  obtain ⟨u,t⟩ := from_aligned s
  have eq (a c) := (split_image_iff h t (e.away s) w a c).trans (pointTests_iff h t w a c)
  rw [eq,eq]
  exact split_spaces s w

/-- All representatives with the stipulated conditions outside the split
primes and membership in the *actual* split scalar images. -/
def localConditions (h : Good r D) (q : J → ℕ) (w : J → F) (a c : F) : Prop :=
  (if c = 0 then 0 < (scalar q a 0 w : ℝ) ∧ atTwoTarget (scalar q a 0 w)
   else atTwoSource (scalar q a 0 w)) ∧
  IsSquare (scalar q a 0 w : ℚ_[5]) ∧
  (∀ (p : ℕ) [Fact p.Prime], (∀ j, p ≠ q j) → IsUnit (scalar q a 0 w : ℤ_[p])) ∧
  splitImage h q w a c

theorem full_coordinates (h : Good r D) (s : Aligned o L f D) (e : covered o r)
    (w : Column n I) (a : F) :
    (localConditions h f w a 0 ↔ a = 0 ∧ ∃! v : Vec n, w = embed L (v,0)) ∧
    (localConditions h f w a 1 ↔ a = dot (eps ∘ f) w ∧ ∃! k : Vec n, w = embed L (0,k)) := by
  obtain ⟨u,t⟩ := from_aligned s
  have eq (c) : localConditions h f w a c ↔ checks h f w a c := by
    rw [localConditions,checks,split_image_iff h t (e.away s)]
  rw [eq,eq]
  exact coordinates h s w a

end
end CasselsRelations.Arith
