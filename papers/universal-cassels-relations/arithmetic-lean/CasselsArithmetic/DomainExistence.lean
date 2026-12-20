module

public import CasselsArithmetic.DomainLift

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Domain
open Primes CasselsRelations.Frame Blocks42 Atlas Coordinate GlobalTag
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable (t : Data o b D g τ) (s : Split D q l)
local notation "X" => Xcurve (b t.ref) D
local notation "Y" => model (coeffA (b t.ref) D) (coeffB (b t.ref) D)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b
local notation "G₀" => t.good t.ref
local notation "ε" => eps ∘ q

omit [Fintype I] in
/-- The left and right kernels have the same dimension, and the entire
left kernel gives exactly the kernel of the primary map. -/
theorem complete :
    ∃ (n : ℕ) (k c : Vec n →ₗ[F] (J → F)) (A : Vec n →+ S),
      Function.Injective k ∧ Function.Injective c ∧
      (∀ w, passes D q w (dot ε w) 1 ↔ ∃ x, k x = w) ∧
      (∀ w, passes D q w 0 0 ↔ ∃ y, c y = w) ∧ Left t s k A := by
  let _ : (X).IsElliptic := (G₀).elliptic.2
  let _ : (Y).IsElliptic := (G₀).elliptic.1
  obtain ⟨n,k,c,ik,ic,hk,hc⟩ := Balance.pair_bases s
  obtain ⟨φ,d,_⟩ := (G₀).quotient
  change Isogeny (Y).toAffine (X).toAffine at φ
  have d' := φ.degree_dual.trans d
  obtain ⟨η,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (φ.dual.natCard_kerCoeff_eq_degree.trans d') (natCard_kummerCoeff (two_unit ℚ))
  have f := isogeny_five (V := Xcurve (b t.ref) D)
    φ.dual d' (G₀).only_two.1 i (k := ((b t.ref).W:ℚ)^2*D) (by unfold coeffB;ring)
  have ex := (Flexible.exhausted (G₀) (t.cert t.ref) t.adm (t.cv t.ref) s).1
  have e := Flexible.local_iff (G₀) (t.cert t.ref) t.adm (t.cv t.ref) s
  have m := Balance.reduced (V := Xcurve (b t.ref) D) φ.dual τ (G₀).only_two.1 s.sp
    d' i f ex k ik (dot ε) (by intros;simp [dot,mul_add,Finset.sum_add_distrib]) (by
      intro w A
      rw [(e w A).2]
      exact and_congr_right fun eq => eq.symm ▸ hk w)
  obtain ⟨A,a⟩ := lift t s k φ d η i m (fun x => (hk _).mpr ⟨x,rfl⟩)
  exact ⟨n,k,c,A,ik,ic,hk,hc,a⟩

end Domain
end
end CasselsRelations.Arith
