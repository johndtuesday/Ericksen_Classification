import AppendixJ.UnmixDomain

/-! The linearized spatial motion at zero mixing in direction 2. -/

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

def velocity2 (h s : ℂ) (z : V) : V :=
  ![z 10,
    z 11,
    0,
    0,
    (h-1)*z 13,
    z 12,
    z 13,
    (-h-s+1)/(s)*z 5,
    z 14,
    z 15,
    -z 13,
    (h+s-1)/(s)*z 5,
    (-h-s+1)/(s)*z 5,
    z 16,
    ((h+s-1)/(s)*z 8 +
      (-h^(2:ℕ)-h*s+h)/(2*s)*z 13),
    ((-h-s+1)/(s)*z 8 +
      (h^(2:ℕ)+h*s-h-2*s)/(2*s)*z 13),
    ((4*h+4*s-4)/(h*s)*z 8 +
      (-2*h-2*s+2)/(s)*z 13)]

theorem motion2 (z : V) :
    Quadratic.shift s u 0 2 z = velocity2 h s z := by
  have good : Check.Regular h s := regular spec e
  rw [Ends.speed_eq spec,e]
  funext k
  fin_cases k <;> simp [velocity2,Ends.speed,Minus.tail20]
  all_goals try simp only [spectrumRight spec e,div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  all_goals try apply Or.inl
  all_goals unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
