import AppendixJ.ThirdFamily

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

/- For each equation retain the third variation on the invariant
family and the mixed second variation on the plane. Their sum gives
the third coefficient on the graph once the two entries are inserted. -/

def c0 (m : ℂ) (_p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -4*m*t*b^2 - 4*a^2*t*b^2 + 8*((m + 1)⁻¹)*x^2*t - 8*x^2*t

def qv0 (m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (u₅ : ℂ) (u₈ : ℂ) : ℂ :=
  4*m*t*u₅ - 4*a*t*u₈

def row0 (m p a x t u₅ u₈ : ℂ) :=
  c0 m p a x t 0 + qv0 m p a x t u₅ u₈

def c7 (m : ℂ) (_p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -16*m*t*b^2 - 16*a^2*t*b^2 - 4*a*x*t^2 - 16*((m + 1)⁻¹)*x^2*t + 16*x^2*t

def qv7 (m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (u₅ : ℂ) (u₈ : ℂ) : ℂ :=
  8*m*t*u₅ - 12*a^2*t*u₅ + 8*a*t*u₈

def row7 (m p a x t u₅ u₈ : ℂ) :=
  c7 m p a x t 0 + qv7 m p a x t u₅ u₈

def c18 (m : ℂ) (_p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  32*m*a*t*b^2 - 4*m*x*t^2 + 32*a^3*t*b^2

def qv18 (m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (u₅ : ℂ) (u₈ : ℂ) : ℂ :=
  -4*m*a*t*u₅ - 8*m*t*u₈ + 16*a^2*t*u₈

def row18 (m p a x t u₅ u₈ : ℂ) :=
  c18 m p a x t 0 + qv18 m p a x t u₅ u₈

def c52 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -7*p*a^2*((m + 1)⁻¹)*x^2*t - p*a^2*x^2*t - 2*p*a*((m + 1)⁻¹)*x^3 + 2*p*a*x^3 + 69*a^2*((m +
    1)⁻¹)*x^2*t - 16*a^2*((p + 1)⁻¹)*t^3 - 8*a^2*x^2*t + 16*a^2*t^3 - 8*a^2*t*b^2 -
    a*(p⁻¹)*((m + 1)⁻¹)*x^3 - 3*a*((m + 1)⁻¹)*x^3 + 2*a*x^3 + 3*(p⁻¹)*((m + 1)⁻¹)*x^2*t -
    2*(p⁻¹)*x^2*t + 23*((m + 1)⁻¹)*x^2*t + 16*((p + 1)⁻¹)*t^3 - 25*x^2*t

def qv52 (_m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (u₅ : ℂ) (u₈ : ℂ) : ℂ :=
  -8*p*a^3*x*u₅ - 14*p*a^3*t*u₈ - 8*a^3*x*u₅ + 42*a^2*t*u₅ + 2*a*(p⁻¹)*x*u₅ + 2*a*x*u₅ -
    34*a*t*u₈ - 2*(p⁻¹)*x*u₈ + 2*(p⁻¹)*t*u₅ - 2*x*u₈

def row52 (m p a x t u₅ u₈ : ℂ) :=
  c52 m p a x t 0 + qv52 m p a x t u₅ u₈

def c79 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -8*p*a^2*((m + 1)⁻¹)*x^2*t - 2*p*a*((m + 1)⁻¹)*x^3 + 2*p*a*x^3 - 72*m*t*b^2 + 56*a^2*((m +
    1)⁻¹)*x^2*t - 8*a^2*x^2*t - 32*a^2*t*b^2 - 2*a*((m + 1)⁻¹)*x^3 + 2*a*x^3 - 28*a*x*t^2 - 48*((m + 1)⁻¹)*x^2*t + 48*x^2*t

def qv79 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (u₅ : ℂ) (u₈ : ℂ) : ℂ :=
  -8*p*a^3*x*u₅ - 24*p*a^3*t*u₈ + 24*m*t*u₅ - 8*a^3*x*u₅ - 12*a^2*t*u₅ + 32*a*t*u₈

def row79 (m p a x t u₅ u₈ : ℂ) :=
  c79 m p a x t 0 + qv79 m p a x t u₅ u₈

def c32 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -4*p*a*((m + 1)⁻¹)*x^2*t + 4*p*a*x^2*t - p*((m + 1)⁻¹)^2*x^3 + 2*p*((m + 1)⁻¹)*x^3 - p*x^3
    - 4*a*((m + 1)⁻¹)*x^2*t + 4*a*x^2*t - (p⁻¹)*((m + 1)⁻¹)^2*x^3 + (p⁻¹)*((m + 1)⁻¹)*x^3 -
    2*((m + 1)⁻¹)^2*x^3 + 3*((m + 1)⁻¹)*x^3 - x^3

def qv32 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (_t : ℂ) (u₅ : ℂ) (_u₈ : ℂ) : ℂ :=
  -4*p*a^2*((m + 1)⁻¹)*x*u₅ + 4*p*a^2*x*u₅ - 4*a^2*((m + 1)⁻¹)*x*u₅ + 4*a^2*x*u₅ + 4*(p⁻¹)*((m
    + 1)⁻¹)*x*u₅ - 4*(p⁻¹)*x*u₅ + 4*((m + 1)⁻¹)*x*u₅ - 4*x*u₅

def row32 (m p a x t u₅ u₈ : ℂ) :=
  c32 m p a x t 0 + qv32 m p a x t u₅ u₈

def c35 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -p*a*((m + 1)⁻¹)*x^3 + p*a*x^3 - a*(p⁻¹)*((m + 1)⁻¹)*x^3 - 2*a*((m + 1)⁻¹)*x^3 + a*x^3 -
    4*(p⁻¹)*x^2*t - 4*x^2*t

def qv35 (_m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (_t : ℂ) (_u₅ : ℂ) (u₈ : ℂ) : ℂ :=
  4*p*a^2*x*u₈ + 4*a^2*x*u₈ - 4*(p⁻¹)*x*u₈ - 4*x*u₈

def row35 (m p a x t u₅ u₈ : ℂ) :=
  c35 m p a x t 0 + qv35 m p a x t u₅ u₈

def c53 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -4*p*a^2*((m + 1)⁻¹)*x^2*t + 4*p*a^2*x^2*t - 4*a^2*((m + 1)⁻¹)*x^2*t + 4*a^2*x^2*t +
    4*(p⁻¹)*((m + 1)⁻¹)*x^2*t - 4*(p⁻¹)*x^2*t + 4*((m + 1)⁻¹)*x^2*t - 4*x^2*t

def qv53 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (_t : ℂ) (u₅ : ℂ) (u₈ : ℂ) : ℂ :=
  -4*p*a^3*((m + 1)⁻¹)*x*u₅ + 4*p*a^3*x*u₅ - 4*p*a^2*((m + 1)⁻¹)*x*u₈ + 4*p*a^2*x*u₈ -
    4*a^3*((m + 1)⁻¹)*x*u₅ + 4*a^3*x*u₅ - 4*a^2*((m + 1)⁻¹)*x*u₈ + 4*a^2*x*u₈ +
    4*a*(p⁻¹)*((m + 1)⁻¹)*x*u₅ - 4*a*(p⁻¹)*x*u₅ + 4*a*((m + 1)⁻¹)*x*u₅ - 4*a*x*u₅ +
    4*(p⁻¹)*((m + 1)⁻¹)*x*u₈ - 4*(p⁻¹)*x*u₈ + 4*((m + 1)⁻¹)*x*u₈ - 4*x*u₈

def row53 (m p a x t u₅ u₈ : ℂ) :=
  c53 m p a x t 0 + qv53 m p a x t u₅ u₈

def c80 (m : ℂ) (_p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  88*m*a*t*b^2 - 8*m*x*t^2 + 32*a^3*t*b^2 + 20*a^2*x*t^2 + 48*a*((m + 1)⁻¹)*x^2*t -
    48*a*x^2*t

def qv80 (m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (u₅ : ℂ) (u₈ : ℂ) : ℂ :=
  -16*m*t*u₈ + 60*a^3*t*u₅ - 56*a^2*t*u₈

def row80 (m p a x t u₅ u₈ : ℂ) :=
  c80 m p a x t 0 + qv80 m p a x t u₅ u₈

def c113 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  -48*m^2*t*b^2 - 360*m*a^2*t*b^2 + 44*m*a*x*t^2 - 8*m*(p⁻¹)*x^2*t - 48*m*x^2*t -
    240*a^4*t*b^2 + 2*a*(p⁻¹)*((m + 1)⁻¹)*x^3 - 2*a*(p⁻¹)*x^3 + 2*a*((m + 1)⁻¹)*x^3 - 2*a*x^3 - 8*(p⁻¹)*((m + 1)⁻¹)*x^2*t + 8*(p⁻¹)*x^2*t - 40*((m + 1)⁻¹)*x^2*t + 40*x^2*t

def qv113 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (u₅ : ℂ) (u₈ : ℂ) : ℂ :=
  16*m^2*t*u₅ + 44*m*a^2*t*u₅ - 40*m*a*t*u₈ - 8*m*(p⁻¹)*x*u₈ + 24*m*(p⁻¹)*t*u₅ - 8*m*x*u₈ - 80*a^3*t*u₈

def row113 (m p a x t u₅ u₈ : ℂ) :=
  c113 m p a x t 0 + qv113 m p a x t u₅ u₈

def c192 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -5*p^2*a^2*((m + 1)⁻¹)*x^2*t + 3*p^2*a^2*x^2*t + 1/2*p^2*a*((m + 1)⁻¹)^2*x^3 - 2*p^2*a*((m +
    1)⁻¹)*x^3 + 3/2*p^2*a*x^3 - 12*p*a^2*((m + 1)⁻¹)*x^2*t + p*a^2*x^2*t + p*a*((m +
    1)⁻¹)^2*x^3 - 9/2*p*a*((m + 1)⁻¹)*x^3 + 5/2*p*a*x^3 + 7*p*((m + 1)⁻¹)*x^2*t - 7*p*x^2*t - 7*a^2*((m + 1)⁻¹)*x^2*t - 2*a^2*x^2*t - a*(p⁻¹)*((m + 1)⁻¹)*x^3 + 1/2*a*((m +
    1)⁻¹)^2*x^3 - 7/2*a*((m + 1)⁻¹)*x^3 + a*x^3 + 7*(p⁻¹)*((m + 1)⁻¹)*x^2*t + 14*((m + 1)⁻¹)*x^2*t - 7*x^2*t

def qv192 (m : ℂ) (p : ℂ) (a : ℂ) (x : ℂ) (t : ℂ) (u₅ : ℂ) (u₈ : ℂ) : ℂ :=
  -2*p^2*a^3*x*u₅ + 6*p^2*a^3*t*u₈ - 2*p^2*a^2*((m + 1)⁻¹)*x*u₈ + 4*p^2*a^2*x*u₈ - 2*p*a^3*((m
    + 1)⁻¹)*x*u₅ - 4*p*a^3*x*u₅ + 6*p*a^3*t*u₈ - 4*p*a^2*((m + 1)⁻¹)*x*u₈ + 6*p*a^2*x*u₈
    + 6*p*a^2*t*u₅ + 4*p*a*x*u₅ - 6*p*a*t*u₈ + 2*p*((m + 1)⁻¹)*x*u₈ - 2*p*x*u₈ -
    2*a^3*((m + 1)⁻¹)*x*u₅ - 2*a^3*x*u₅ - 2*a^2*((m + 1)⁻¹)*x*u₈ + 2*a^2*x*u₈ + 6*a^2*t*u₅ + 2*a*(p⁻¹)*((m + 1)⁻¹)*x*u₅ + 4*a*(p⁻¹)*x*u₅ + 2*a*((m + 1)⁻¹)*x*u₅ + 8*a*x*u₅ -
    6*a*t*u₈ + 2*(p⁻¹)*((m + 1)⁻¹)*x*u₈ - 6*(p⁻¹)*t*u₅ + 4*((m + 1)⁻¹)*x*u₈ - 2*x*u₈ -
    6*t*u₅

def row192 (m p a x t u₅ u₈ : ℂ) :=
  c192 m p a x t 0 + qv192 m p a x t u₅ u₈

end
end Ericksen.AppendixJ.Third
