import ZUFace

/-! Both square-root laws hold for a single global four-lift. The
laws are imposed on the kernel of the source quadratic character. -/
noncomputable section
open TauCeti ContCohomology WeierstrassCurve CasselsRelations.Arith
namespace FourSelmer.Bridge
open Mixed Delta
section
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
    {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)} {A : CharBit K}
    {T U : X.TorsionCoeff 2} {H : X.TorsionCoeff 4}
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K

def Reads (z : Lift x) (A : CharBit K) (n : U ≠ 0) (w : L) : Prop :=
  ∀ g : G, A.bit g = 0 → ∃ r, up X r = z.a.val g ∧ Sees (K:=K) g w (test n r)

theorem from_residual (p : ∀ g : G, x.val g = select T (A.bit g))
    (q : (2:ℕ) • H = up X T) (z : Lift x) (n : U ≠ 0) (w : L)
    (d : ∀ g : G, A.bit g = 0 →
      Sees (K:=K) g w (test n (residual z (raise A p q) g))) :
    Reads z A n w := by
  intro g h
  let r := residual z (raise A p q) g
  refine ⟨r,?_, d g h⟩
  · dsimp only [r]
    rw [residual_eq]
    change select H (A.bit g) - z.a.val g = _
    rw [h,select,ite_eq_left rfl,zero_sub]
    apply neg_eq_of_add_eq_zero_left
    rw [←two_smul ℕ,z.twice,p,h,select,ite_eq_left rfl,map_zero]
end

variable {X : WeierstrassCurve ℚ} [X.IsElliptic]
    {x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)} {A : CharBit ℚ}
    {T U V : X.TorsionCoeff 2}
    {s e i j a b c d : SeparableClosure ℚ}
local notation "G" => AbsoluteGaloisGroup ℚ

theorem global_lift (t : Face T e) (u : Face U i) (v : Face V j)
    (ie : i ≠ e) (je : j ≠ e) (ij : i ≠ j)
    (m : Controlled A s) (N : NormDatum s (i-e) a b) (M : NormDatum s (j-e) c d)
    (p : ∀ g : G, x.val g = select T (A.bit g)) :
    ∃ z : Lift x, Reads z A u.nz (gamma s a b (i-e)) ∧ Reads z A v.nz (gamma s c d (j-e)) := by
  obtain ⟨H,q⟩ := FourLift.half T
  let B : Split.Basis X := ⟨U,V,u.nz,v.nz,u.ne v ij,u.invariant,v.invariant⟩
  obtain ⟨f,hf,df,rf⟩ := one_axis t u ie m N p q
  obtain ⟨g,hg,dg,rg⟩ := one_axis t v je m M p q
  obtain ⟨z,l⟩ := prescribe (raise A p q) B f g hf hg df dg
  refine ⟨z,from_residual p q z u.nz _ ?_,from_residual p q z v.nz _ ?_⟩
  · intro k hk
    have w : test u.nz (residual z (raise A p q) k) = f k := (l k).1
    rw [w]
    exact rf k hk
  intro k hk
  have w : test v.nz (residual z (raise A p q) k) = g k := (l k).2
  rw [w]
  exact rg k hk

#print axioms global_lift
end FourSelmer.Bridge
