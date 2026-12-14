import AppendixJ.NormalLinear

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

def metric (s u : ℂ) : D3 := ![s,1,u]
def rate (a : ℂ) : D3 := ![1,-a,0]

def bracketBase (a : ℂ) (i : Fin 3) (j : Fin 9) : ℂ :=
  match i.val, j.val with
  | 0, 0 => a
  | 0, 1 => 1
  | 1, 0 => -a^2
  | 1, 1 => -a
  | _, _ => 0

def bracketLin (s u a : ℂ) (z : V) (i : Fin 3) (j : Fin 9) : ℂ :=
  match i.val, j.val with
  | 0, 0 => 2*a*z 1 + a*z 5 + 2*z 0 + z 13*(s - 1)/(2*(u - 1)) - z 8 + z 9
  | 0, 1 => 2*z 1
  | 0, 2 => 2*a*z 3*(s - 1)/(u - 1) + 2*z 10*(s - 1)/(u - 1) + 2*z 6*(s - 1)/(u - 1)
  | 0, 3 => a*z 4 + z 11 + z 12 + z 3
  | 0, 4 => -2*a*z 3*(s - u)/(u - 1) - 2*z 10*(s - u)/(u - 1) + 2*z 4 - 2*z 6*(s - u)/(u - 1)
  | 0, 5 => a*s*z 8*(u - 1)/(s - u)
  | 0, 6 => 2*z 6
  | 0, 7 => -a*z 4 - z 11 - z 3
  | 0, 8 => a*z 5 + z 13*(s - 1)/(2*(u - 1))
  | 1, 0 => -2*a*z 0
  | 1, 1 => z 9
  | 1, 2 => 2*a*z 4*(s - 1)/(s - u) + 2*z 11*(s - 1)/(s - u) + 2*z 7*(s - 1)/(s - u)
  | 1, 3 => a*z 7 + z 10 + z 6
  | 1, 4 => -2*a*z 4
  | 1, 5 => z 13*(s - 1)/(2*(u - 1)) - z 8
  | 1, 6 => 2*a*z 4*(u - 1)/(s - u) - 2*a*z 6 + 2*z 11*(u - 1)/(s - u) + 2*z 7*(u - 1)/(s - u)
  | 1, 7 => -a*z 7 - z 10 + z 14 - z 6
  | 1, 8 => -z 5*(s - u)/(s*(u - 1))
  | 2, 0 => z 10
  | 2, 1 => z 11
  | 2, 3 => a*u*z 8*(s - 1)/(s - u)
  | 2, 4 => z 13*(s - u)/(u - 1)
  | 2, 5 => z 12
  | 2, 6 => z 13
  | 2, 7 => -u*z 5*(s - 1)/(s*(u - 1))
  | 2, 8 => z 14
  | _, _ => 0

def forceBase (a : ℂ) (j : Fin 27) : ℂ :=
  match j.val with
  | 0 => 2*a^2
  | 1 => 2*a
  | _ => 0

def forceLin (s u a : ℂ) (z : V) (j : Fin 27) : ℂ :=
  match j.val with
  | 0 => -3*a^2*z 1 - a*z 0 - 2*a*z 13*(s - 1)/(u - 1) + 3*a*z 8 - 5*a*z 9 - z 5*(2*a^2*s*u - 2*a^2*s + s - u)/(s*(u - 1))
  | 1 => a*z 1 - z 0 - 3*z 9
  | 2 => -8*a*z 10*(s - 1)/(u - 1) - 2*a*z 4*(s - 1)/(s - u) - 2*a*z 6*(s - 1)/(u - 1) - 8*z 11*(s - 1)/(s - u) - 2*z 3*(s - 1)*(2*a^2*s - 2*a^2*u + u - 1)/((s - u)*(u - 1)) - 2*z 7*(s - 1)*(a^2*s - a^2*u + 2*u - 2)/((s - u)*(u - 1))
  | 3 => a^2*z 4 - 2*a*z 11 - a*z 12 - a*z 3 - a*z 7 - 2*z 10 + z 6
  | 4 => 4*a^2*z 3*(s - u)/(u - 1) + 8*a*z 10*(s - u)/(u - 1) + 4*a*z 4 + 2*a*z 6*(s - u)/(u - 1) + 4*z 11 + 2*z 7*(a^2*s - a^2*u + 2*u - 2)/(u - 1)
  | 5 => -z 13*(s - 1)/(u - 1)
  | 6 => -4*a*z 10 - 2*a*z 4*(u - 1)/(s - u) - 4*a*z 6 - 8*z 11*(u - 1)/(s - u) - 2*z 3*(2*a^2*s - 2*a^2*u + u - 1)/(s - u) - 4*z 7*(u - 1)/(s - u)
  | 7 => -a^2*z 4 + 2*a*z 11 + a*z 3 + a*z 7 + 2*z 10 - z 14 - z 6
  | 8 => -a*z 13*(s - 1)/(u - 1)
  | 9 => a^2*z 4 - 2*a*z 11 - a*z 12 - a*z 3 - 2*z 10 + z 14
  | 10 => a*z 4 - 2*z 11 - z 3
  | 11 => -2*a^2*u*z 8*(s - 1)^2/((s - u)*(u - 1)) - 2*z 13*(s - 1)/(u - 1)
  | 12 => a^2*u*z 5*(s - 1)/(s - u) + a*z 13*(s^2*u - 2*s^2 + 2*s*u - 2*u^2 + u)/(2*(s - u)*(u - 1))
  | 13 => 2*a^2*u*z 8*(s - 1)/(u - 1)
  | 14 => -a*s*z 14*(u - 1)/(s - u)
  | 15 => -2*z 13
  | 16 => a*z 13*(s - u)/(u - 1) - u*z 5*(s - 1)/(s*(u - 1))
  | 17 => -a*z 12
  | 18 => a^2*z 7 + 2*a*z 10 - a*z 6
  | 19 => a*z 7 - z 6
  | 20 => -2*a*z 13*(s - 1)/(u - 1) + 2*u*z 5*(s - 1)^2/(s*(s - u)*(u - 1))
  | 21 => -a^2*u*z 8*(s - 1)/(s - u) - z 13
  | 22 => 2*a*z 13*(s - u)/(u - 1)
  | 23 => z 14
  | 24 => 2*u*z 5*(s - 1)/(s*(s - u))
  | 25 => u*z 8*(s - 1)/(s*(u - 1)) - z 13*(s^2*u - 2*s*u^2 + 2*s*u - 2*s + u)/(2*s*(u - 1)^2)
  | 26 => z 12*(s - u)/(s*(u - 1))
  | _ => 0

def gradientBase (a : ℂ) (i : Fin 3) (j : Fin 6) : ℂ :=
  match i.val, j.val with
  | 0, 0 => -2*a
  | 1, 0 => 2*a^2
  | _, _ => 0

def gradientLin (s u a : ℂ) (z : V) (i : Fin 3) (j : Fin 6) : ℂ :=
  match i.val, j.val with
  | 0, 0 => -a*z 1 + z 0 + 3*z 9
  | 0, 1 => -a^2*z 4 + 2*a*z 11 + a*z 12 + a*z 3 + 2*z 10 - z 14 + z 15 + z 16*(s - 1)/(2*(u - 1))
  | 0, 2 => -a*z 4 + 2*z 11 + z 3
  | 0, 3 => a*s*z 14*(u - 1)/(s - u)
  | 0, 4 => 2*z 13
  | 0, 5 => a*z 12 + z 16*(s - 1)/(2*(u - 1))
  | 1, 0 => -3*a^2*z 1 - a*z 0 - a*z 13*(s - 1)/(u - 1) + 3*a*z 8 - 5*a*z 9 - z 5*(2*a^2*s*u - 2*a^2*s + s - u)/(s*(u - 1))
  | 1, 1 => -2*a^2*z 3 - 4*a*z 10 - 2*a*z 4*(u - 1)/(s - u) - a*z 6 - 2*z 11*(u - 1)/(s - u) - z 7*(a^2*s - a^2*u + 2*u - 2)/(s - u)
  | 1, 2 => -a*z 7 + z 15 + z 6
  | 1, 3 => -z 14 + z 16*(s - 1)/(2*(u - 1))
  | 1, 4 => -2*a*z 13
  | 1, 5 => -z 12*(s - u)/(s*(u - 1))
  | 2, 0 => z 15
  | 2, 1 => -a^2*u*z 8*(s - 1)/(s - u) - z 13
  | 2, 2 => -a*z 13*(s - u)/(u - 1) + u*z 5*(s - 1)/(s*(u - 1))
  | 2, 3 => a*u*z 13*(s - 1)^2/(2*(s - u)*(u - 1)) + u*z 5*(s - 1)*(a^2*s*u - a^2*s - s + u)/(s*(s - u)*(u - 1))
  | 2, 4 => z 16
  | 2, 5 => -u*z 13*(s - 1)^2/(2*s*(u - 1)^2) - u*z 8*(s - 1)*(a^2*s*u - a^2*s - s + u)/(s*(s - u)*(u - 1))
  | _, _ => 0

variable {s u : ℂ} (spec : Angle.Simple s u) (a : ℂ) (z : V)

theorem metric_ratio (s u : ℂ) : labelRatio (metric s u) = (s-1)/(1-u) := rfl

include spec in
theorem metric_plus : labelRatio (metric s u)+1 = (s-u)/(1-u) := by
  have nu := sub_ne_zero.mpr spec.u1.symm
  rw [metric_ratio]
  field_simp

end
end Ericksen.AppendixJ.Normal
