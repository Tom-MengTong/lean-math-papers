module

public import CasselsArithmetic.MarkedFour

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

open TauCeti
variable {a b : ℚ} [(model a b).IsElliptic] {u v u' v' : Closure}
theorem HalfData.lift4_map (h : HalfData a b u v) (k : HalfData a b u' v')
    (σ : AbsoluteGaloisGroup ℚ) (l : σ u = u') (m : σ v = v') :
    σ • h.lift4 = k.lift4 := by
  apply Subtype.ext
  rw [coe_smul_torsionCoeff]
  simp only [lift4,liftPoint,smul_pointCoeffEquiv,Point.map_some]
  apply congrArg (model a b).pointCoeffEquiv
  rw [Point.some.injEq]
  simp [l,m]

variable {D : ℕ} {g : Closure}
theorem mapped_label (hg : g^2 = 5) (σ : AbsoluteGaloisGroup ℚ) : (σ g)^2 = 5 := by
  rw [← map_pow,hg,map_ofNat]

theorem signU (σ : AbsoluteGaloisGroup ℚ) (D : ℕ) (g : Closure) :
    σ (radU D g) = radU D (σ g) ∨ σ (radU D g) = -radU D (σ g) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,radU_sq,radU_sq,map_mul,map_add,map_mul,map_natCast,map_ofNat,map_ofNat]

theorem signV (σ : AbsoluteGaloisGroup ℚ) (D : ℕ) (g : Closure) :
    σ (radV D g) = radV D (σ g) ∨ σ (radV D g) = -radV D (σ g) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,radV_sq,radV_sq,map_mul,map_mul,map_natCast,map_ofNat]

variable {r s : Row} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]

/-- The two sign decisions are shared by every row. -/
theorem transport_lift (h : Good r D) (k : Good s D) (hg : g^2 = 5)
    (σ : AbsoluteGaloisGroup ℚ)
    (f : (Xcurve r D).TorsionCoeff 4 ≃+ (Xcurve s D).TorsionCoeff 4)
    (ht : f (marked4 (-2*coeffA r D) (coeffT r D)) = marked4 (-2*coeffA s D) (coeffT s D))
    (hp : f (rad_data h (mapped_label hg σ)).lift4 = (rad_data k (mapped_label hg σ)).lift4) :
    f (σ • (rad_data h hg).lift4) = σ • (rad_data k hg).lift4 := by
  have hr := rad_data h (mapped_label hg σ)
  have hs := rad_data k (mapped_label hg σ)
  rcases signU σ D g with u|u <;> rcases signV σ D g with v|v
  · rw [HalfData.lift4_map _ (rad_data h (mapped_label hg σ)) σ
          (by simp [first,u]) (by simp [second,v]),
        HalfData.lift4_map _ (rad_data k (mapped_label hg σ)) σ
          (by simp [first,u]) (by simp [second,v]),hp]
  · rw [HalfData.lift4_map _ (rad_data h (mapped_label hg σ)).flip σ
          (by simp [first,u]) (by simp [second,v]),
        HalfData.lift4_map _ (rad_data k (mapped_label hg σ)).flip σ
          (by simp [first,u]) (by simp [second,v]),
        hr.lift4_flip,hs.lift4_flip,map_add,hp,ht]
  · rw [HalfData.lift4_map _ (rad_data h (mapped_label hg σ)).flip.both σ
          (by simp [first,u]) (by simp [second,v]),
        HalfData.lift4_map _ (rad_data k (mapped_label hg σ)).flip.both σ
          (by simp [first,u]) (by simp [second,v]),
        hr.flip.lift4_neg,hs.flip.lift4_neg,hr.lift4_flip,hs.lift4_flip,
        map_neg,map_add,hp,ht]
  · rw [HalfData.lift4_map _ (rad_data h (mapped_label hg σ)).both σ
          (by simp [first,u]) (by simp [second,v]),
        HalfData.lift4_map _ (rad_data k (mapped_label hg σ)).both σ
          (by simp [first,u]) (by simp [second,v]),
        hr.lift4_neg,hs.lift4_neg,map_neg,hp]

end
end CasselsRelations.Arith
