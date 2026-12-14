import AppendixJ.PolarLayer

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

/- Write m = (u-1)/(s-u), p = sm. A common change of scale removes
the stretch denominators from the six multipliers. The transfer back
to the proposed vector is verified separately. -/

def b32 (m p a : ℂ) :=
  a^2*m*(a^2*p - 1)*(9*a^8*p^3 + 40*a^6*m*p^3 + 22*a^6*m*p^2 + 22*a^6*p^3 + 4*a^6*p^2 -
    16*a^4*m^2*p^3 + 24*a^4*m^2*p^2 + 13*a^4*m^2*p + 24*a^4*m*p^3 - 136*a^4*m*p^2 - 124*a^4*m*p +
    13*a^4*p^3 - 124*a^4*p^2 - 128*a^4*p + 536*a^2*m^2*p^2 + 610*a^2*m^2*p + 128*a^2*m^2 +
    610*a^2*m*p^2 + 1012*a^2*m*p + 384*a^2*m + 128*a^2*p^2 + 384*a^2*p + 256*a^2 - 379*m^2*p -
    352*m^2 - 352*m*p - 352*m)

def b35 (m p a : ℂ) :=
  -2*a*m*(p + 1)*(a^2*p - 1)*(a^4*p + 4*a^2*m*p + a^2*m + a^2*p - 3*m)*(11*a^4*p - 8*a^2*m*p -
    a^2*m - a^2*p + 28*a^2 - m)

def b53 (m p a : ℂ) :=
  4*a*(m + 1)*(p + 1)*(a^10*p^3 + 3*a^8*m*p^3 + 5*a^8*p^2 - 8*a^6*m^2*p^3 - 5*a^6*m^2*p^2 -
    a^6*m^2*p - 5*a^6*m*p^3 - 20*a^6*m*p^2 - a^6*p^3 - 12*a^6*p - 5*a^4*m^2*p^2 - 20*a^4*m^2*p -
    5*a^4*m^2 - 20*a^4*m*p^2 - 11*a^4*m*p - 12*a^4*m - 5*a^4*p^2 - 12*a^4*p + 5*a^2*m^2*p +
    13*a^2*m^2 + 13*a^2*m*p + 4*a^2*m + 2*m^2)

def b80 (m p a : ℂ) :=
  2*(p + 1)*(2*a^4*p - a^2*m*p + a^2 - 2*m)*(a^4*p + 4*a^2*m*p + a^2*m + a^2*p - 3*m)*(3*a^4*p -
    4*a^2*m*p - a^2*m - a^2*p - 4*a^2 + 3*m)

def b113 (m p a : ℂ) :=
  2*a*(p + 1)*(2*a^2*p + 1)*(a^4*p + 4*a^2*m*p + a^2*m + a^2*p - 3*m)*(3*a^4*p - 4*a^2*m*p -
    a^2*m - a^2*p - 4*a^2 + 3*m)

def b192 (m p a : ℂ) :=
  6*a*m*(a^2*p - 1)*(a^4*p + 4*a^2*m*p + a^2*m + a^2*p - 3*m)*(3*a^4*p - 4*a^2*m*p - a^2*m -
    a^2*p - 4*a^2 + 3*m)

def weights (m p a : ℂ) : Fin 6 → ℂ :=
  ![b32 m p a, b35 m p a, b53 m p a, b80 m p a, b113 m p a, b192 m p a]

end
end Ericksen.AppendixJ.Balance
