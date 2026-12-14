import AppendixJ.QuadForces

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u : ℂ} (spec : Angle.Simple s u) (a : ℂ) (z : V)
include spec

theorem force5 :
    quad a z (forceAt (metric s u) bx qx 5) =
      q5 a (gap s u) (Pivot.scale s u) z := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm

  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,quad_y,var_mul,base_b,var_b,bracket_lin spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff]]
  simp [labelPart,labelIndex,finProdFinEquiv,
    q5,gap,Pivot.scale,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl]
  simp only [show 1-u = -(u-1) by ring,neg_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
  generalize eq1 : s - u = g at ne ⊢
  generalize eq2 : u - 1 = b at un ⊢
  generalize eq3 : s - 1 = d at sn ⊢
  ring_nf
  linear_combination
    (g⁻¹*(-a*d*s⁻¹*s*z 4^2 - 4*a*d*z 4^2 + 4*a*g*s⁻¹*s*z 1*z 5 - 2*a*g*s⁻¹*s*z 2*z 4 -
      a*s⁻¹*s^2*z 2^2 + a*s⁻¹*s*u^2*z 2^2 - 3*a*s^2*z 6^2 + 3*a*s*z 6^2 + 4*d*z 11*z 4 +
      4*d*z 4*z 7 + 4*g*s⁻¹*s*z 0*z 5)/4) * (mul_inv_cancel₀ un) +
    (g⁻¹*(-a*d*z 4^2 + 4*a*g*z 1*z 5 - 2*a*g*z 2*z 4 - a*s*z 2^2 + a*u^2*z 2^2 + 4*g*z 0*z 5)/4) * (mul_inv_cancel₀ spec.s0) +
    ((2*a*z 1*z 5 - a*z 2*z 4 + 2*z 0*z 5)/2) * (mul_inv_cancel₀ ne) +
    (-(-4*a*b⁻¹*z 4*z 6 + 4*a*g⁻¹^2*s*z 2*z 4 - 4*a*g⁻¹^2*u^2*z 2*z 4 + 3*a*g⁻¹*s*z 6^2 -
      9*a*g⁻¹*z 4^2 - 4*b⁻¹*z 11*z 6 - 4*b⁻¹*z 12*z 6 - 4*b⁻¹*z 3*z 6 + 4*g⁻¹^2*s*z 11*z 2 +
      4*g⁻¹^2*s*z 2*z 7 - 4*g⁻¹^2*u^2*z 11*z 2 - 4*g⁻¹^2*u^2*z 2*z 7)/4) * eq3 +
    (g⁻¹^2*z 2*(a*z 4 + z 11 + z 7)*(b^2 + g + s - u^2 + u - 1)) * eq1 +
    (-g⁻¹^2*z 2*(g + u)*(b + u - 1)*(a*z 4 + z 11 + z 7)) * eq2 +
    (z 2*(g*g⁻¹ + 1)*(a*z 4 + z 11 + z 7)) * (mul_inv_cancel₀ ne)

end
end Ericksen.AppendixJ.Quadratic
