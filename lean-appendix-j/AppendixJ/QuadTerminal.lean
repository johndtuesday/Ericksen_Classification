import AppendixJ.QuadPass

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u : ℂ} (spec : Angle.Simple s u) (a : ℂ) (z : V)
include spec

theorem last21 :
    varC a z (lastField (metric s u) bx qx tx 2 1) =
      -2*u/s*(2*(ratio s u*a^2-1)*(a*z 5+z 8)+Pivot.scale s u*(ratio s u*a^2+1)*z 13) := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  have f := Normal.forcing spec a
  simp [lastField,terminal,trans_lin spec f,transportLin,top_lin spec f,
    turn,forceLin,gradientLin,bracketLin,weight_value,rate,scale_eq,ratio,gap,Pivot.scale,metric_ratio]
  simp only [show 1-u = -(u-1) by ring,neg_inv,div_eq_mul_inv,mul_inv_rev,inv_inv,
    ← inv_pow]
  generalize eq1 : s - u = g at ne ⊢
  generalize eq2 : u - 1 = b at un ⊢
  generalize eq3 : s - 1 = d at sn ⊢
  ring_nf
  simp only [inv_inv]
  linear_combination
    (-2*a^3*b*d^2*d⁻¹^2*g⁻¹*u*z 5 - 2*a^3*d*d⁻¹*g⁻¹*s⁻¹*s*u^2*z 5 + 2*a^3*d*d⁻¹*g⁻¹*s⁻¹*s*u*z 5 -
      a^2*b*d^3*b⁻¹*d⁻¹^2*g⁻¹*u*z 13 - 4*a^2*b*d^2*d⁻¹^2*g⁻¹*u*z 8 - a^2*d^3*d⁻¹^2*g⁻¹*u*z 13 -
      a^2*d^2*d⁻¹*g⁻¹*u*z 13 + 2*a^2*d*g⁻¹*s⁻¹*s*u*z 13 + 2*a*d*d⁻¹*g⁻¹*s⁻¹*s*u*z 5 -
      2*a*d*d⁻¹*g⁻¹*s⁻¹*u^2*z 5 + 2*a*d*d⁻¹*s⁻¹*u*z 5 - 6*b*d*d⁻¹^2*z 13 + d^2*b⁻¹*d⁻¹*s⁻¹*u*z 13 +
      4*d*d⁻¹*s⁻¹*u*z 8 - 3*b⁻¹*d⁻¹*s⁻¹*s^2*u*z 13 + 6*b⁻¹*d⁻¹*s⁻¹*s*u^2*z 13 -
      6*b⁻¹*d⁻¹*s⁻¹*s*u*z 13 + 6*b⁻¹*d⁻¹*s⁻¹*s*z 13 - 3*b⁻¹*d⁻¹*s⁻¹*u*z 13) * (mul_inv_cancel₀ un) +
    (4*a^3*b*g⁻¹*u*z 5 - 2*a^3*d*d⁻¹*g⁻¹*u^2*z 5 + 2*a^3*d*d⁻¹*g⁻¹*u*z 5 + 4*a^2*b*g⁻¹*u*z 8 +
      2*a^2*d*g⁻¹*u*z 13 + 2*a*d*d⁻¹*g⁻¹*u*z 5 - 3*b⁻¹*d⁻¹*s*u*z 13 + 6*b⁻¹*d⁻¹*u^2*z 13 -
      6*b⁻¹*d⁻¹*u*z 13 + 6*b⁻¹*d⁻¹*z 13) * (mul_inv_cancel₀ spec.s0) +
    (-2*a^3*b*d*d⁻¹*g⁻¹*u*z 5 - 2*a^3*b*g⁻¹*u*z 5 - 2*a^3*g⁻¹*u^2*z 5 + 2*a^3*g⁻¹*u*z 5 -
      4*a^2*b*d*d⁻¹*g⁻¹*u*z 8 - 4*a^2*b*g⁻¹*u*z 8 - a^2*d^2*d⁻¹*g⁻¹*u*z 13 -
      2*a^2*d*g⁻¹*u*z 13 - 2*a*g⁻¹*s⁻¹*u^2*z 5 + 2*a*g⁻¹*u*z 5 + 2*a*s⁻¹*u*z 5 -
      6*b*d⁻¹*z 13 + d*b⁻¹*s⁻¹*u*z 13 + 4*s⁻¹*u*z 8) * (mul_inv_cancel₀ sn) +
    (-3*b⁻¹*s⁻¹*u*z 13) * eq3 +
    (-3*b⁻¹*u*z 13*(d⁻¹ - s⁻¹)) * eq1 +
    (-2*a^3*g⁻¹*u*z 5 - 2*a*b*g⁻¹*s⁻¹*z 5 - 2*a*g⁻¹*s⁻¹*u*z 5 - 2*a*g⁻¹*s⁻¹*z 5 +
      2*a*g⁻¹*z 5 - 2*a*s⁻¹*z 5 + 3*b*b⁻¹*d⁻¹*z 13 + 3*b*b⁻¹*s⁻¹*z 13 - 3*g*b⁻¹*d⁻¹*z 13 +
      3*g*b⁻¹*s⁻¹*z 13 - 3*b⁻¹*d⁻¹*s⁻¹*z 13 + 3*b⁻¹*d⁻¹*u*z 13 - 3*b⁻¹*d⁻¹*z 13 +
      3*b⁻¹*s⁻¹*u*z 13) * eq2 +
    (3*z 13*(b*d⁻¹ + b*s⁻¹ - g*d⁻¹ + g*s⁻¹ - d⁻¹*s⁻¹ + s⁻¹)) * (mul_inv_cancel₀ un) +
    (-2*a*b*g⁻¹*z 5 - 2*a*g⁻¹*z 5 + 3*b*d⁻¹*z 13 + 3*g*b⁻¹*d⁻¹*z 13 + 3*g*d⁻¹*z 13 -
      3*b⁻¹*d⁻¹*z 13) * (mul_inv_cancel₀ spec.s0) +
    (s⁻¹*(2*a*b*g⁻¹*z 5 + 2*a*g⁻¹*z 5 - 3*b*d⁻¹*z 13 - 3*g*b⁻¹*d⁻¹*z 13 - 3*g*d⁻¹*z 13 +
      3*b⁻¹*d⁻¹*z 13)) * (eq1 + eq2) +
    (-3*d⁻¹*s⁻¹*z 13*(g - 1)) * (mul_inv_cancel₀ un) +
    (2*a*s⁻¹*z 5*(b + 1)) * (mul_inv_cancel₀ ne) +
    (-3*s⁻¹*z 13*(b + g*b⁻¹ + g + 1)) * (mul_inv_cancel₀ sn) +
    (3*d⁻¹*s⁻¹*z 13*(b + g*b⁻¹ + g + 1)) * (eq1 + eq2 - eq3) +
    (3*g*d⁻¹*s⁻¹*z 13) * (mul_inv_cancel₀ un)
end
end Ericksen.AppendixJ.Quadratic
