import AppendixJ.PolarLayer

namespace Ericksen.AppendixJ.Polar
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 3500000

/- A polynomial candidate for the six multipliers in the order of
Pivot.cubicIndices. Twice the denominator-cleared solution with row 192
as the reference. tests/check_polar.py reads these expressions directly.
Their pairings with the coframe rows remain explicit hypotheses. -/
def candidate32 (s u a : ℂ) : ℂ :=
  (s*u*a^2 - s*a^2 - s + u)*((9*s^3*(s - u)^2*(u - 1)^3)*a^8 + (2*s^2*(s - 1)*(s - u)*(u
    - 1)^2*(11*s*u - 9*s + 9*u^2 - 11*u))*a^6 + (s*(u - 1)*(13*s^4*u^2 - 150*s^4*u + 9*s^4
    - 2*s^3*u^3 + 216*s^3*u^2 + 334*s^3*u - 36*s^3 - 27*s^2*u^4 + 34*s^2*u^3 - 782*s^2*u^2
    + 34*s^2*u - 27*s^2 - 36*s*u^4 + 334*s*u^3 + 216*s*u^2 - 2*s*u + 9*u^4 - 150*u^3 +
    13*u^2))*a^4 + (2*(s - u)*(64*s^4*u^2 + 64*s^4*u + 177*s^3*u^3 - 729*s^3*u^2 +
    31*s^3*u + 9*s^3 + 27*s^2*u^4 - 416*s^2*u^3 + 1546*s^2*u^2 - 416*s^2*u + 27*s^2 +
    9*s*u^4 + 31*s*u^3 - 729*s*u^2 + 177*s*u + 64*u^3 + 64*u^2))*a^2 + (-(s - u)^2*(u -
    1)*(352*s^2*u + 27*s*u^2 - 758*s*u + 27*s + 352*u)))*a^2

def candidate35 (s u a : ℂ) : ℂ :=
  -2*a*u*(u - 1)*(s - 1)*(s*u*a^2 - s*a^2 - s + u)*(s^2*a^4 + s^2*a^2 - s*u*a^4 +
    3*s*u*a^2 - 3*s*a^2 - 3*s - u*a^2 + 3*u)*((11*s*(s - u)*(u - 1))*a^4 + (-s^2*u +
    29*s^2 - 7*s*u^2 - 42*s*u - 7*s + 29*u^2 - u)*a^2 + (-(s - u)*(u - 1)))

def candidate53 (s u a : ℂ) : ℂ :=
  4*a*u*((s^3*(s - u)^2*(u - 1)^2)*a^10 + (s^2*(s - u)*(u - 1)*(5*s^2 + 3*s*u^2 - 16*s*u
    + 3*s + 5*u^2))*a^8 + (-s*(s^4*u^2 - 2*s^4*u + 13*s^4 + 3*s^3*u^3 + 9*s^3*u^2 -
    75*s^3*u + 15*s^3 + 4*s^2*u^4 - 54*s^2*u^3 + 172*s^2*u^2 - 54*s^2*u + 4*s^2 + 15*s*u^4
    - 75*s*u^3 + 9*s*u^2 + 3*s*u + 13*u^4 - 2*u^3 + u^2))*a^6 + (-(s - u)*(5*s^4*u + 7*s^4
    + 10*s^3*u^2 - 55*s^3*u + 21*s^3 - 10*s^2*u^3 + 54*s^2*u^2 - 54*s^2*u + 10*s^2 -
    21*s*u^3 + 55*s*u^2 - 10*s*u - 7*u^3 - 5*u^2))*a^4 + ((s - u)^2*(13*s^2*u - 9*s^2 -
    8*s*u^2 + 8*s*u - 8*s - 9*u^2 + 13*u))*a^2 + (2*(s - u)^3*(u - 1)))*(s - 1)^2

def candidate80 (s u a : ℂ) : ℂ :=
  2*u*(s - 1)*(s^2*a^4 + s^2*a^2 - s*u*a^4 + 3*s*u*a^2 - 3*s*a^2 - 3*s - u*a^2 +
    3*u)*((2*s*(s - u)*(u - 1))*a^4 + ((s - 1)*(s - u^2))*a^2 + (-2*(s - u)*(u -
    1)))*((3*s*(s - u)*(u - 1))*a^4 + (-s^2*u - 3*s^2 - 3*s*u^2 + 14*s*u - 3*s - 3*u^2 -
    u)*a^2 + (3*(s - u)*(u - 1)))

def candidate113 (s u a : ℂ) : ℂ :=
  2*a*u*(s - 1)*(s - u)*(2*s*u*a^2 - 2*s*a^2 + s - u)*(s^2*a^4 + s^2*a^2 - s*u*a^4 +
    3*s*u*a^2 - 3*s*a^2 - 3*s - u*a^2 + 3*u)*((3*s*(s - u)*(u - 1))*a^4 + (-s^2*u - 3*s^2
    - 3*s*u^2 + 14*s*u - 3*s - 3*u^2 - u)*a^2 + (3*(s - u)*(u - 1)))

def candidate192 (s u a : ℂ) : ℂ :=
  6*a*(u - 1)*(s - u)*(s*u*a^2 - s*a^2 - s + u)*(s^2*a^4 + s^2*a^2 - s*u*a^4 + 3*s*u*a^2
    - 3*s*a^2 - 3*s - u*a^2 + 3*u)*((3*s*(s - u)*(u - 1))*a^4 + (-s^2*u - 3*s^2 - 3*s*u^2
    + 14*s*u - 3*s - 3*u^2 - u)*a^2 + (3*(s - u)*(u - 1)))

def proposed (s u a : ℂ) : Fin 6 → ℂ :=
  ![candidate32 s u a,
    candidate35 s u a,
    candidate53 s u a,
    candidate80 s u a,
    candidate113 s u a,
    candidate192 s u a]

end
end Ericksen.AppendixJ.Polar
