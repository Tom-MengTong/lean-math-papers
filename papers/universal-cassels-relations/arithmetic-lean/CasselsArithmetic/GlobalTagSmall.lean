module

public import CasselsArithmetic.GlobalTagTame

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace GlobalTag
open Primes CasselsRelations.Frame
open Mixed ResiduePair
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "X" => Xcurve r D
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "Z" => Z1 G U
local notation "T₀" => T r D
local notation "P₀" => globalLabel h hg
local notation "x₁" => test (Pnz h hg)
local notation "x₂" => test (Tnz r D)
local notation "base" => H1 G U
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000


variable {J : Type} [Fintype J] {q l : J → ℕ} (t : SplitData D q l)
    {a : J → F}
    {x : H1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)}
    {ξ : Z1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)}
    (e : H1pi _ _ ξ = x)
local notation "S" => Primes.scalar q (dot (eps ∘ q) a) 0 a
local notation "R" => Primes.scalar q 0 0 a

include t in
theorem Secondary.real (u : Secondary x S) (v : dot (eps ∘ q) a = 0)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ) :
    (X).torsionRes τ 2 x = 0 := by
  rw [v] at u
  obtain ⟨z,rfl,f⟩ := u
  have eq : Delta.localRep τ z = 0 := by
    apply Subtype.ext
    funext σ
    let s := absoluteGaloisGroupMap τ σ
    have read : Mixed.Reads s (R:Closure) 0 := by
      have p (i : J) : Mixed.Reads s (q i) 0 := by
        obtain ⟨y,j⟩ := IsAlgClosed.exists_pow_nat_eq (q i:Closure) (by decide : 0 < 2)
        have g₀ : s y = y := SmallPlace.fixes τ (real_square (Nat.cast_nonneg _)) j σ
        exact ⟨y,j,by simp [g₀]⟩
      simpa [dot] using product a p
    have l := (f s).2.unique read (nonzero t a _)
    have n : z.val s = 0 := by simpa using l
    unfold Delta.localRep
    erw [cocyclesMap1_apply,n,map_zero]
    rfl
  rw [← Delta.local_class,eq,map_zero]

include h in
theorem Secondary.two {d : ℕ} (cr : Certified r d) (m : D ≡ 13 [MOD 40]) (u : Secondary x S)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[2])
    (mem : (X).torsionRes τ 2 x ∈ (ordMap X ℚ_[2]).range) :
    (X).torsionRes τ 2 x = 0 :=
  SmallPlace.two_zero h cr m mem (u.localize τ)

include h in
theorem Secondary.five {d : ℕ} (cr : Certified r d) (m : D ≡ 13 [MOD 40]) (u : Secondary x S)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[5])
    (mem : (X).torsionRes τ 2 x ∈ (ordMap X ℚ_[5]).range) :
    (X).torsionRes τ 2 x = 0 :=
  SmallPlace.five_zero h cr m mem (u.localize τ)

include t h in
theorem Primary.two {d : ℕ} (cr : Certified r d) (m : D ≡ 13 [MOD 40]) (u : Primary x R)
    (v : dot (eps ∘ q) a = 0)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[2])
    (mem : (X).torsionRes τ 2 x ∈ (ordMap X ℚ_[2]).range) :
    (X).torsionRes τ 2 x = 0 ∨ (X).torsionRes τ 2 x = Twist.mark r D ℚ_[2] := by
  obtain ⟨u,j,k⟩ := u.localize τ
  apply SmallPlace.two_mark h cr m mem k
  rw [j]
  rcases (t.dyadic a 0).mpr v.symm with s|s
  · exact Or.inl s
  exact Or.inr (by simpa [mul_comm] using s)

end GlobalTag
end
end CasselsRelations.Arith
