import AppendixJ.NormalValues

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

theorem weight_value (j : Fin 17) : wt j = ![1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,3] j := by
  fin_cases j <;> rfl

/-- First variation of the velocity with its scale component removed.
The two terminal readings are specified separately. -/
def turn (s u a : ℂ) (z : V) (i : Fin 3) (last : Fin 2 → ℂ) (j : Fin 17) : ℂ :=
  (match j.val with
   | 0 => bracketLin s u a z i 0
   | 1 => bracketLin s u a z i 1
   | 2 => bracketLin s u a z i 2
   | 3 => bracketLin s u a z i 3
   | 4 => bracketLin s u a z i 4
   | 5 => bracketLin s u a z i 5
   | 6 => bracketLin s u a z i 6
   | 7 => bracketLin s u a z i 7
   | 8 => bracketLin s u a z i 8
   | 9 => gradientLin s u a z i 0
   | 10 => gradientLin s u a z i 1
   | 11 => gradientLin s u a z i 2
   | 12 => gradientLin s u a z i 3
   | 13 => gradientLin s u a z i 4
   | 14 => gradientLin s u a z i 5
   | 15 => last 0
   | 16 => last 1
   | _ => 0) - rate a i * (wt j * z j)

def terminalLin (s u a : ℂ) (z : V) (i : Fin 3) (j : Fin 2) : ℂ :=
  match i.val, j.val with
  | 0, 0 => 2*a^2*z 4 - a*z 11 - 2*a*z 3 + z 10 + 3*z 15
  | 0, 1 => 2*z 16
  | 1, 0 => 2*a^2*z 3 + 3*a*z 10 + 5*a*z 14 - 7*a*z 15 - 2*a*z 16*(s - 1)/(u - 1) + 2*a*z 4*(u - 1)/(s - u) - z 11*(9*a^2*s - 9*a^2*u - 2*u + 2)/(s - u) + 2*z 7*(a^2*s - a^2*u + u - 1)/(s - u) - z 12*(6*a^2*s*u - 6*a^2*s + s - u)/(s*(u - 1))
  | 1, 1 => -2*a*z 16
  | _, _ => 0

def transportLin (s u a : ℂ) (z : V) (i : Fin 3) (j : Fin 6) : ℂ :=
  match i.val, j.val with
  | 0, 0 => -2*a^2*z 1 - 2*a*z 0 - a*z 13*(s - 1)/(u - 1) + 3*a*z 8 - 2*a*z 9 - z 5*(2*a^2*s*u - 2*a^2*s + s - u)/(s*(u - 1))
  | 0, 1 => a^2*z 12 - a^2*z 3 - 2*a*z 10 - a*z 14 + a*z 15 + a*z 16*(s - 1)/(2*(u - 1)) - a*z 4*(a^2*s - a^2*u + 2*u - 2)/(s - u) - a*z 6 + 2*z 11*(a^2*s - a^2*u - u + 1)/(s - u) - z 7*(a^2*s - a^2*u + 2*u - 2)/(s - u)
  | 0, 2 => -a^2*z 4 + 2*a*z 11 + a*z 3 - a*z 7 + z 15 + z 6
  | 0, 3 => z 14*(a^2*s*u - a^2*s - s + u)/(s - u) + z 16*(s - 1)/(2*(u - 1))
  | 0, 5 => a*z 16*(s - 1)/(2*(u - 1)) + z 12*(a^2*s*u - a^2*s - s + u)/(s*(u - 1))
  | 1, 0 => 2*a^2*z 4 - 2*a*z 3
  | 2, 0 => 2*a^2*z 7 - 2*a*z 6
  | _, _ => 0

def topLin (s u a : ℂ) (z : V) (i : Fin 3) (j : Fin 27) : ℂ :=
  match i.val, j.val with
  | 0, 0 => -9*a^2*z 1 - 9*a*z 0 - 5*a*z 13*(s - 1)/(u - 1) - 2*a*z 8*(a^2*s*u - a^2*s - 3*s + 3*u)/(s - u) - 21*a*z 9 - 2*z 5*(a^2*s*u - a^2*s + s - u)/(s*(u - 1))
  | 0, 2 => -20*a*z 10*(s - 1)/(u - 1) + 8*a*z 14*(s - 1)/(u - 1) - 8*a*z 15*(s - 1)/(u - 1) - 4*a*z 16*(s - 1)^2/(u - 1)^2 + 2*a*z 4*(s - 1)*(3*a^2*s - 3*a^2*u + u - 1)/((s - u)*(u - 1)) - 4*a*z 6*(s - 1)/(u - 1) - 2*z 11*(s - 1)*(9*a^2*s - 9*a^2*u + 11*u - 11)/((s - u)*(u - 1)) - 2*z 12*(s - 1)*(6*a^2*s - 6*a^2*u + u - 1)/((s - u)*(u - 1)) - 2*z 3*(s - 1)*(7*a^2*s - 7*a^2*u + 5*u - 5)/((s - u)*(u - 1)) - 4*z 7*(s - 1)*(a^2*s - a^2*u + 2*u - 2)/((s - u)*(u - 1))
  | 0, 3 => 8*a^2*z 4 - 10*a*z 11 - 4*a*z 12 - 2*a*z 3*(a^2*s - a^2*u + 3*u - 3)/(u - 1) - 2*a*z 7 - 2*z 10*(a^2*s - a^2*u + 3*u - 3)/(u - 1) - z 14*(a^2*s*u - a^2*s - 2*s + 2*u)/(s - u) - 2*z 15 - z 16*(s - 1)/(u - 1) - 2*z 6*(a^2*s - a^2*u - 2*u + 2)/(u - 1)
  | 0, 4 => 12*a^2*z 12*(s - u)/(u - 1) + 10*a^2*z 3*(s - u)/(u - 1) + 16*a*z 10*(s - u)/(u - 1) - 8*a*z 14*(s - u)/(u - 1) + 8*a*z 15*(s - u)/(u - 1) + 4*a*z 16*(s - 1)*(s - u)/(u - 1)^2 - 2*a*z 4*(3*a^2*s - 3*a^2*u - 4*u + 4)/(u - 1) + 2*z 11*(9*a^2*s - 9*a^2*u + 4*u - 4)/(u - 1) + 4*z 7*(a^2*s - a^2*u + 2*u - 2)/(u - 1)
  | 0, 6 => -8*a*z 10 + 4*a*z 14 - 4*a*z 15 - 2*a*z 16*(s - 1)/(u - 1) + 2*a*z 4*(u - 1)/(s - u) - 12*a*z 6 - 2*z 11*(6*a^2*s - 6*a^2*u + 11*u - 11)/(s - u) - 2*z 12*(4*a^2*s - 4*a^2*u + u - 1)/(s - u) - 2*z 3*(6*a^2*s - 6*a^2*u + 5*u - 5)/(s - u) - 8*z 7*(u - 1)/(s - u)
  | 0, 7 => -8*a^2*z 4 + 10*a*z 11 + 2*a*z 12 + 2*a*z 3*(a^2*s - a^2*u + 3*u - 3)/(u - 1) + 2*a*z 7 + 2*z 10*(a^2*s - a^2*u + 3*u - 3)/(u - 1) - 3*z 14 + 2*z 15 + z 16*(s - 1)/(2*(u - 1)) + 2*z 6*(a^2*s - a^2*u - 2*u + 2)/(u - 1)
  | 0, 8 => -3*a*z 13*(s - 1)/(u - 1)
  | 0, 9 => 7*a^2*z 4 - 2*a^2*z 6*(s - u)/(u - 1) - 11*a*z 11 - 3*a*z 12 - a*z 3*(2*a^2*s - 2*a^2*u + 7*u - 7)/(u - 1) - 2*z 10*(a^2*s - a^2*u + 3*u - 3)/(u - 1) - z 14*(a^2*s*u - a^2*s - 3*s + 3*u)/(s - u) - 2*z 15 - z 16*(s - 1)/(2*(u - 1))
  | 0, 12 => a^3*s*u*z 8*(s - 1)*(u - 1)/(s - u)^2 + 2*a^2*u*z 5*(s - 1)/(s - u) + 3*a*z 13*(s^2*u - 2*s^2 + 2*s*u - 2*u^2 + u)/(2*(s - u)*(u - 1))
  | 0, 16 => -a*u*z 8*(s - 1)/(s - u) + 3*a*z 13*(s - u)/(u - 1) - 2*u*z 5*(s - 1)/(s*(u - 1))
  | 0, 17 => -a^2*s*z 14*(u - 1)/(s - u) - a*z 12
  | 0, 26 => a*z 14 + z 12*(s - u)/(s*(u - 1))
  | 1, 1 => 7*a^2*z 1 + 7*a*z 0 + 3*a*z 13*(s - 1)/(u - 1) - 9*a*z 8 + 19*a*z 9 + 3*z 5*(2*a^2*s*u - 2*a^2*s + s - u)/(s*(u - 1))
  | 1, 2 => 20*a^2*z 4*(s - 1)/(s - u) + 20*a*z 11*(s - 1)/(s - u) + 4*a*z 3*(s - 1)*(6*a^2*s - 6*a^2*u + u - 1)/((s - u)*(u - 1)) + 10*a*z 7*(s - 1)*(a^2*s - a^2*u + 3*u - 3)/((s - u)*(u - 1)) + 2*z 10*(s - 1)*(19*a^2*s - 19*a^2*u + u - 1)/((s - u)*(u - 1)) - 2*z 14*(s - 1)*(a^2*s - a^2*u + 2*u - 2)/((s - u)*(u - 1)) - 8*z 15*(s - 1)/(s - u) + 2*z 6*(s - 1)*(7*a^2*s - 7*a^2*u - 3*u + 3)/((s - u)*(u - 1))
  | 1, 4 => -24*a^3*z 3*(s - u)/(u - 1) - 28*a^2*z 4 - 14*a^2*z 6*(s - u)/(u - 1) - 16*a*z 11 - 2*a*z 7*(5*a^2*s - 5*a^2*u + 14*u - 14)/(u - 1) - 2*z 10*(19*a^2*s - 19*a^2*u + 2*u - 2)/(u - 1) + 2*z 14*(a^2*s - a^2*u + 2*u - 2)/(u - 1) + 4*z 15
  | 1, 6 => 8*a^2*z 4*(u - 1)/(s - u) + 8*a*z 11*(u - 1)/(s - u) + 4*a*z 3*(4*a^2*s - 4*a^2*u + u - 1)/(s - u) + 18*a*z 7*(u - 1)/(s - u) + 2*z 10*(8*a^2*s - 8*a^2*u + u - 1)/(s - u) - 4*z 14*(u - 1)/(s - u) - 8*z 15*(u - 1)/(s - u) + 2*z 6*(8*a^2*s - 8*a^2*u - 3*u + 3)/(s - u)
  | 1, 9 => 6*a^2*z 3 + 9*a*z 10 - 2*a*z 15 - a*z 16*(s - 1)/(2*(u - 1)) - 4*a*z 4*(a^2*s - a^2*u - u + 1)/(s - u) - a*z 6 + 2*z 11*(a^2*s - a^2*u + 2*u - 2)/(s - u) + z 7*(3*a^2*s - 3*a^2*u + 4*u - 4)/(s - u) + z 12*(a^2*s*u - a^2*s - s + u)/(s*(u - 1))
  | 1, 14 => a^2*s*z 14*(u - 1)/(s - u) + a*z 12
  | 1, 17 => a^2*z 12 + a*z 14 - a*z 16*(s - 1)/(2*(u - 1))
  | 2, 14 => a*u*z 13*(s - 1)^2/(2*(s - u)*(u - 1)) + a*u*z 8*(s - 1)*(a^2*s*u - a^2*s - s + u)/(s - u)^2
  | _, _ => 0

end
end Ericksen.AppendixJ.Normal
