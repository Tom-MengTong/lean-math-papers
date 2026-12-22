import CVRep
import CVFormula

/-! Isolate the classical comparison on actual Selmer elements. There is
no matrix, support, word, local choice or sampling parameter in this input.
We use only the case with two equal positive entries in the second triple. -/
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
open FourSelmer.Replace FourSelmer.Place.Cover
namespace FourSelmer.Pick
variable {W : WeierstrassCurve ℚ} {τ : QFinPlaces} {σ : QRealPlace}
    {T : Type} [AddCommGroup T]

abbrev ShaForm (W : WeierstrassCurve ℚ) (τ : QFinPlaces) (σ : QRealPlace)
    (T : Type) [AddCommGroup T] :=
  Character.PerfectQuotient (Tier.localSha W τ (fun _ : Unit => σ)) T

def signedPair (D : ShaForm W τ σ T) (x y : Two W τ σ) : ℂ :=
  sgn (Character.bit (D.B (D.q (Tier.shaMap W τ (fun _ : Unit => σ) x))
    (D.q (Tier.shaMap W τ (fun _ : Unit => σ) y))))

/-- The classical geometric formula is a hypothesis, as is identification of
the given quotient pairing with the one used in this computation. -/
def CasselsOn [W.IsElliptic] [W.IsCharNeTwoNF] (U V : ℚ)
    (D : ShaForm W τ σ T) : Prop :=
  ∀ (x y : Two W τ σ) (a b c : ℚ) (i : Other) (q : ℕ), q ≠ 0 →
    Represents x U V a b c → Represents y U V q (i.second q) (i.third q) →
    ∀ (L : Line b c (U+V)) (R : i.Face U V a b c),
      i.Formula L R q (signedPair D x y)

#print axioms signedPair
#print axioms CasselsOn
end FourSelmer.Pick
