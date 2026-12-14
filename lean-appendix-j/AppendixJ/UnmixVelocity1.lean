import AppendixJ.UnmixDomain

/-! The linearized spatial motion at zero mixing in direction 1. -/

namespace Ericksen.AppendixJ.Unmixed
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u h : ℂ}

variable (spec : Angle.Simple s u) (e : Pivot.scale s u = h)
include spec e

def velocity1 (h s : ℂ) (z : V) : V :=
  ![0,
    z 9,
    ((2*h)/(h-1)*z 7 +
      (2*h)/(h-1)*z 11),
    (z 6 +
      z 10),
    0,
    (-z 8 +
      (h)/(2)*z 13),
    ((2)/(h-1)*z 7 +
      (2)/(h-1)*z 11),
    (-z 6 +
      (-z 10 +
      z 14)),
    (1-h)/(s)*z 5,
    (1-h)/(s)*z 5,
    ((-2)/(h-1)*z 7 +
      (-2)/(h-1)*z 11),
    (z 6 +
      z 15),
    (-z 14 +
      (h)/(2)*z 16),
    0,
    (1-h)/(s)*z 12,
    ((2)/(h-1)*z 7 +
      ((2)/(h-1)*z 11 +
      (1-h)/(s)*z 12)),
    0]

theorem motion1 (z : V) :
    Quadratic.shift s u 0 1 z = velocity1 h s z := by
  have good : Check.Regular h s := regular spec e
  rw [Ends.speed_eq spec,e]
  funext k
  fin_cases k <;> simp [velocity1,Ends.speed,Minus.tail20]
  all_goals try simp only [spectrumRight spec e,div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  all_goals unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
