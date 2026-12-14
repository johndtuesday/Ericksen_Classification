import AppendixJ.UnmixDomain

/-! The linearized spatial motion at zero mixing in direction 0. -/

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

def velocity0 (h _s : ℂ) (z : V) : V :=
  ![((z 0 +
      -z 8) +
      (z 9 +
      (h)/(2)*z 13)),
    z 1,
    (-z 2 +
      (2*h*z 6 +
      2*h*z 10)),
    (z 11 +
      z 12),
    (z 4 +
      ((2-2*h)*z 6 +
      (2-2*h)*z 10)),
    -z 5,
    z 6,
    (-z 3 +
      (-z 7 +
      -z 11)),
    (-z 8 +
      (h)/(2)*z 13),
    (z 0 +
      z 9),
    (-z 14 +
      (z 15 +
      (h)/(2)*z 16)),
    z 3,
    -2*z 12,
    0,
    (-2*z 14 +
      (h)/(2)*z 16),
    z 10,
    -z 16]

theorem motion0 (z : V) :
    Quadratic.shift s u 0 0 z = velocity0 h s z := by
  have good : Check.Regular h s := regular spec e
  rw [Ends.speed_eq spec,e]
  funext k
  fin_cases k <;> simp [velocity0,Ends.speed,Minus.tail20]
  all_goals try simp only [spectrumRight spec e,div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  all_goals unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
