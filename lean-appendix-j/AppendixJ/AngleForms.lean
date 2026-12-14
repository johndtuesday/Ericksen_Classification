import AppendixJ.AngleIdentities

namespace Ericksen.AppendixJ.Angle
open Polynomial
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 9500
variable (s u a : ℂ)

/- Numerators and denominators from cylinder-angle-relative/certificates/forms.json,
in the angle a itself. These are identities before division. -/

theorem form_B_num :
    2*(s-1)*(gp s u).eval (a^2)/3 =
      2/3*s^2*u*a^2 - 2/3*s^2*a^2 + 2/3*s^2 - 2/3*s*u*a^2 - 2/3*s*u + 2/3*s*a^2 - 2/3*s +
      2/3*u := by
  simp only [N,R,gm,gp,D,L,H,tilt,E3,eval_step,eval_C]
  ring

theorem form_B_den :
    (D s u).eval (a^2) =
      s^2*u*a^4 - s^2*a^4 - 1/3*s^2*a^2 - s*u^2*a^4 + 1/3*s*u^2*a^2 + s*u*a^4 - s*u +
      1/3*s*a^2 + s - 1/3*u^2*a^2 + u^2 - u := by
  simp only [N,R,gm,gp,D,L,H,tilt,E3,eval_step,eval_C]
  ring

theorem form_C_num :
    (gm s u).eval (a^2)*(gp s u).eval (a^2)/3 =
      1/3*s^2*u^2*a^4 - 2/3*s^2*u*a^4 + 1/3*s^2*a^4 - 1/3*s^2 + 2/3*s*u - 1/3*u^2 := by
  simp only [N,R,gm,gp,D,L,H,tilt,E3,eval_step,eval_C]
  ring

theorem form_C_den :
    u*a^2*(D s u).eval (a^2) =
      s^2*u^2*a^6 - s^2*u*a^6 - 1/3*s^2*u*a^4 - s*u^3*a^6 + 1/3*s*u^3*a^4 + s*u^2*a^6 -
      s*u^2*a^2 + 1/3*s*u*a^4 + s*u*a^2 - 1/3*u^3*a^4 + u^3*a^2 - u^2*a^2 := by
  simp only [N,R,gm,gp,D,L,H,tilt,E3,eval_step,eval_C]
  ring

theorem form_k_num :
    N s u (a^2) =
      2/3*s^4*u^2*a^10 - 1/9*s^4*u^2*a^8 - 4/3*s^4*u*a^10 - 10/9*s^4*u*a^8 + 2/3*s^4*a^10 +
      11/9*s^4*a^8 + 2/3*s^4*a^6 + 1/9*s^4*a^4 - 2/3*s^3*u^3*a^10 + 5/9*s^3*u^3*a^8 -
      1/9*s^3*u^3*a^6 + 4/3*s^3*u^2*a^10 + s^3*u^2*a^8 - 17/9*s^3*u^2*a^6 - 2/3*s^3*u*a^10 -
      s^3*u*a^8 + 19/9*s^3*u*a^6 + 17/9*s^3*u*a^4 + 1/9*s^3*u*a^2 - 5/9*s^3*a^8 -
      19/9*s^3*a^6 - 19/9*s^3*a^4 - 5/9*s^3*a^2 - 11/9*s^2*u^3*a^8 + 19/9*s^2*u^3*a^6 -
      2/3*s^2*u^3*a^4 + 10/9*s^2*u^2*a^8 - 19/9*s^2*u^2*a^6 - 19/9*s^2*u^2*a^4 +
      10/9*s^2*u^2*a^2 + 1/9*s^2*u*a^8 + 17/9*s^2*u*a^6 + 19/9*s^2*u*a^4 - s^2*u*a^2 -
      2/3*s^2*u + 1/9*s^2*a^6 + 2/3*s^2*a^4 + 11/9*s^2*a^2 + 2/3*s^2 - 2/3*s*u^3*a^6 +
      19/9*s*u^3*a^4 - 11/9*s*u^3*a^2 - 17/9*s*u^2*a^4 + s*u^2*a^2 + 4/3*s*u^2 -
      10/9*s*u*a^2 - 4/3*s*u - 1/9*u^3*a^4 + 5/9*u^3*a^2 - 2/3*u^3 - 1/9*u^2*a^2 + 2/3*u^2 := by
  simp only [N,R,gm,gp,D,L,H,tilt,E3,eval_step,eval_C]
  ring

theorem form_k_den :
    u*(s-1)*a^2*(L s u).eval (a^2) =
      s^4*u^2*a^10 - 2/9*s^4*u^2*a^8 - s^4*u*a^10 - s^4*u*a^8 - 2/9*s^4*u*a^6 - s^3*u^3*a^10
      + s^3*u^3*a^8 - 2/9*s^3*u^3*a^6 + 2/3*s^3*u^2*a^8 - 2*s^3*u^2*a^6 - 2/9*s^3*u^2*a^4 +
      s^3*u*a^10 + 2*s^3*u*a^8 + 8/3*s^3*u*a^6 + s^3*u*a^4 + s^2*u^3*a^10 - 2*s^2*u^3*a^8 +
      8/3*s^2*u^3*a^6 - s^2*u^3*a^4 - s^2*u^2*a^10 - 2/3*s^2*u^2*a^8 + 2/3*s^2*u^2*a^4 +
      s^2*u^2*a^2 - s^2*u*a^8 - 8/3*s^2*u*a^6 - 2*s^2*u*a^4 - s^2*u*a^2 + s*u^3*a^8 -
      8/3*s*u^3*a^6 + 2*s*u^3*a^4 - s*u^3*a^2 + 2/9*s*u^2*a^8 + 2*s*u^2*a^6 - 2/3*s*u^2*a^4
      + 2/9*s*u*a^6 + s*u*a^4 + s*u*a^2 + 2/9*u^3*a^6 - u^3*a^4 + u^3*a^2 + 2/9*u^2*a^4 -
      u^2*a^2 := by
  simp only [N,R,gm,gp,D,L,H,tilt,E3,eval_step,eval_C]
  ring

end
end Ericksen.AppendixJ.Angle
