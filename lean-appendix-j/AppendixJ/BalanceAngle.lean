import AppendixJ.BalanceBinary
import AppendixJ.AngleIdentities

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 8200000
set_option maxRecDepth 12000

variable (m d a : ℂ)

theorem lead_formula :
    3*(Angle.D (1+m*d+d) (1+m*d)).eval (a^2) =
      d^2*head m ((1+m*d+d)*m) a := by
  simp only [Angle.D,Angle.eval_step,Polynomial.eval_C,Angle.H,head]
  ring

theorem numerator_formula :
    9*m*Angle.R (1+m*d+d) (1+m*d) (a^2) =
      d^2*num m ((1+m*d+d)*m) a := by
  simp only [Angle.R,Angle.L,Angle.E3,Angle.tilt,Angle.eval_step,Polynomial.eval_C,Angle.H,num]
  ring

theorem balance_formula (s u b : ℂ) :
    Angle.A s b*(Angle.D s u).eval b - 6*Angle.R s u b = -3*(Angle.L s u).eval b := by
  unfold Angle.R
  linear_combination -(Angle.denominator_identity s u b)

end
end Ericksen.AppendixJ.Balance
