import AppendixJ.PolarLayer

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

/- The free coordinates have order 2, 6, 7, 9, 11, 13, 15. The five
products below are linearly independent on this seven-dimensional
space when a is nonzero. They use the same two linear forms as
the successive square calculation on the independent section. -/
def products (m a : ℂ) (y : Fin 7 → ℂ) : Fin 5 → ℂ :=
  let W := y 2 + y 4
  let T := 2*a*y 4 + y 6
  ![y 3*(a*y 1-3*m*W), y 3*T, y 5*y 1, y 5*W, y 5*T]

def column0 (m p a : ℂ) : Fin 6 → ℂ :=
  ![0,
    0,
    0,
    32,
    -32*(a^2+m)/a,
    32*(p+1)*(a^2*p+1)/(a*(a^2*p-1))]

def column1 (m p a : ℂ) : Fin 6 → ℂ :=
  ![0,
    0,
    0,
    0,
    192*m,
    -64*(p + 1)*(2*a^2*p + 1)/(a^2*p - 1)]

def column2 (m p a : ℂ) : Fin 6 → ℂ :=
  ![4*(a^4*p + 2*a^2*m*p + a^2*m + a^2*p - m)/(a*m*(a^2*p - 1)),
    8*(m + 1)/m,
    16,
    0,
    16*(m + 1),
    -2*(a^4*p^2 + 6*a^2*m*p^2 + 5*a^2*m*p + 5*a^2*p^2 + 4*a^2*p - 13*m*p - 12*m - 12*p -
    12)/(m*(a^2*p - 1))]

def mixed (m p a : ℂ) :=
  (12*a^6*m*p^3 + 12*a^6*m*p^2 + 12*a^6*p^3 + 12*a^6*p^2 - 17*a^4*m^2*p^3 - 5*a^4*m^2*p^2 +
    10*a^4*m^2*p - 5*a^4*m*p^3 + 3*a^4*m*p^2 + 8*a^4*m*p + 10*a^4*p^3 + 8*a^4*p^2 - 2*a^4*p +
    39*a^2*m^2*p^2 + 41*a^2*m^2*p + 6*a^2*m^2 + 41*a^2*m*p^2 + 37*a^2*m*p - 4*a^2*m + 6*a^2*p^2 -
    4*a^2*p - 10*a^2 - 22*m^2*p - 20*m^2 - 20*m*p - 20*m)/(a*m*(a^2*p - 1)^2)

def column3 (m p a : ℂ) : Fin 6 → ℂ :=
  ![2*(3*a^2*m*p + a^2*m + a^2*p + a^2 - 2*m)/(a^2*(a^2*p - 1)),
    2*a*(m + 1)*(2*a^2*p - m*p - m - p - 3)/(m*(a^2*p - 1)),
    4*(a^2 + m)/a,
    0,
    -4*(m + 1)*(3*a^4*p - 5*a^2*m*p + 4*a^2*m + 4*a^2*p - 3*a^2 + 5*m)/(a*(a^2*p - 1)),
    mixed m p a]

def column4 (m p a : ℂ) : Fin 6 → ℂ :=
  ![4/a,
    4*(m + 1)/m,
    -8,
    0,
    -8*(m + 1),
    2*(5*a^2*m*p^2 + 6*a^2*m*p + 6*a^2*p^2 + 6*a^2*p + 15*m*p + 14*m + 14*p + 14)/(m*(a^2*p - 1))]

def chartTable (m p a : ℂ) : Fin 5 → Fin 6 → ℂ :=
  ![column0 m p a, column1 m p a, column2 m p a, column3 m p a, column4 m p a]

def predicted (m p a : ℂ) (y : Fin 7 → ℂ) : Fin 6 → ℂ :=
  ∑ j, products m a y j • chartTable m p a j

end
end Ericksen.AppendixJ.Balance
