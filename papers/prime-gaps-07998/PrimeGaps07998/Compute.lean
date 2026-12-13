import PrimeGaps07998.Packed

/-!
# Recursive integer checker for absolute integrals

On [-D,D] the coefficients of the local polynomial are integers.
The signed primitive is multiplied by L. A sign is used only where
the constant term on the subinterval exceeds the variation bound.
-/
namespace PrimeGaps.Fourier.Cert

def signed (j : ℕ) (a : ℤ) : ℤ := if j = 0 then a else 2*a

def phase (i j n : ℕ) := ((2*i+1)*j + 128*n) % 512

def moment (i n j : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: l =>
    signed j a * ↑(j^n : ℕ) * cosInt (phase i j n) + moment i n (j+1) l

def coeff (i n : ℕ) : ℤ :=
  moment i n 0 nodes * ↑(R^n * E^(11-n) * (L / Nat.factorial n) : ℕ)

def slope (b : ℕ → ℤ) := nsum (fun n => (b n).natAbs * n * D^(n-1)) 12

def val (b : ℕ → ℤ) (x : ℤ) := isum (fun n => b n * x^n) 12

def anti (b : ℕ → ℤ) (x : ℤ) :=
  isum (fun n => b n * (↑(L / (n+1)) : ℤ) * x^(n+1)) 12

def coarse (b : ℕ → ℤ) (x : ℤ) (d : ℕ) :=
  2*d*L*((val b x).natAbs + d*slope b)

def exactCost (b : ℕ → ℤ) (x : ℤ) (d : ℕ) :=
  (anti b (x+d) - anti b (x-d)).natAbs

def certify (b : ℕ → ℤ) (x : ℤ) : ℕ → ℕ
  | 0 => coarse b x 1
  | r+1 =>
    let d := 2^(r+1)
    if d*slope b ≤ (val b x).natAbs then exactCost b x d
    else if ((val b x).natAbs + d*slope b)*10^7 ≤ den then coarse b x d
    else certify b (x-↑(2^r : ℕ)) r + certify b (x+↑(2^r : ℕ)) r

def checkCell (i : ℕ) := certify (coeff i) 0 12
def cap := N * D * den * L
end PrimeGaps.Fourier.Cert
