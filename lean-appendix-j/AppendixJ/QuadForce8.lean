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

theorem force8 :
    quad a z (forceAt (metric s u) bx qx 8) =
      q8 a (gap s u) (Pivot.scale s u) z := by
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
    q8,gap,Pivot.scale,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl]
  simp only [show 1-u = -(u-1) by ring,neg_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
  generalize eq1 : s - u = g at ne ⊢
  generalize eq2 : u - 1 = b at un ⊢
  generalize eq3 : s - 1 = d at sn ⊢
  ring_nf
  linear_combination
    (-g⁻¹*(-4*a*d*z 3*z 4 - 4*a*d*z 4*z 7 + 2*a*g*s⁻¹*s*z 1*z 8 + 4*a*s*z 3*z 4 -
      4*a*z 3*z 4 - 4*d*z 11*z 3 - 4*d*z 11*z 7 - 4*d*z 3*z 7 - 4*d*z 7^2 + 2*g*s⁻¹*s*z 0*z 8 -
      g*s⁻¹*s*z 2*z 6 + 4*s*z 11*z 3 + 4*s*z 3*z 7 - 4*z 11*z 3 - 4*z 3*z 7)/2) * (mul_inv_cancel₀ un) +
    (-(-4*a*d*b⁻¹^2*z 2*z 3 + 4*a*g*g⁻¹*z 1*z 8 + d*g*b⁻¹*g⁻¹*z 6^2 - 4*d*b⁻¹^2*z 10*z 2 -
      4*d*b⁻¹^2*z 2*z 6 - g*b⁻¹*g⁻¹*z 2^2 + 3*g*b⁻¹*g⁻¹*z 4^2 + 4*g*g⁻¹*z 0*z 8 -
      2*g*g⁻¹*z 2*z 6 + b⁻¹*z 2^2)/4) * (mul_inv_cancel₀ spec.s0) +
    (-(4*a*z 1*z 8 + d*b⁻¹*z 6^2 + b⁻¹*s⁻¹*u^2*z 2^2 - 3*b⁻¹*s⁻¹*z 4^2 - b⁻¹*z 2^2 +
      3*b⁻¹*z 4^2 + 4*z 0*z 8 - 2*z 2*z 6)/4) * (mul_inv_cancel₀ ne) +
    ((4*a*b⁻¹^2*s⁻¹*u^2*z 2*z 3 - 4*a*b⁻¹^2*z 2*z 3 - 4*a*b⁻¹*z 6*z 7 - 8*a*g⁻¹*z 3*z 4 +
      4*b⁻¹^2*s⁻¹*u^2*z 10*z 2 + 4*b⁻¹^2*s⁻¹*u^2*z 2*z 6 - 4*b⁻¹^2*z 10*z 2 -
      4*b⁻¹^2*z 2*z 6 - 3*b⁻¹*s⁻¹*z 4^2 - 4*b⁻¹*z 10*z 6 + 5*b⁻¹*z 6^2 - 8*g⁻¹*z 11*z 3 -
      8*g⁻¹*z 3*z 7)/4) * eq3 +
    (-b⁻¹*(4*a*b⁻¹*s⁻¹*u^2*z 2*z 3 - 4*a*b⁻¹*z 2*z 3 + 4*b⁻¹*s⁻¹*u^2*z 10*z 2 + 4*b⁻¹*s⁻¹*u^2*z 2*z 6 -
      4*b⁻¹*z 10*z 2 - 4*b⁻¹*z 2*z 6 - 3*s⁻¹*z 4^2)/4) * eq1 +
    (-b⁻¹*(4*a*b^2*b⁻¹*s⁻¹*z 2*z 3 + 4*a*b*g*b⁻¹*s⁻¹*z 2*z 3 + 4*a*b*b⁻¹*s⁻¹*u*z 2*z 3 +
      4*a*b*b⁻¹*s⁻¹*z 2*z 3 + 4*a*g*b⁻¹*s⁻¹*u*z 2*z 3 + 4*a*g*b⁻¹*s⁻¹*z 2*z 3 +
      4*a*b⁻¹*s⁻¹*u^2*z 2*z 3 - 4*a*b⁻¹*z 2*z 3 + 4*b^2*b⁻¹*s⁻¹*z 10*z 2 + 4*b^2*b⁻¹*s⁻¹*z 2*z 6 +
      4*b*g*b⁻¹*s⁻¹*z 10*z 2 + 4*b*g*b⁻¹*s⁻¹*z 2*z 6 + 4*b*b⁻¹*s⁻¹*u*z 10*z 2 +
      4*b*b⁻¹*s⁻¹*u*z 2*z 6 + 4*b*b⁻¹*s⁻¹*z 10*z 2 + 4*b*b⁻¹*s⁻¹*z 2*z 6 + 4*g*b⁻¹*s⁻¹*u*z 10*z 2 +
      4*g*b⁻¹*s⁻¹*u*z 2*z 6 + 4*g*b⁻¹*s⁻¹*z 10*z 2 + 4*g*b⁻¹*s⁻¹*z 2*z 6 + 4*b⁻¹*s⁻¹*u^2*z 10*z 2 +
      4*b⁻¹*s⁻¹*u^2*z 2*z 6 - 4*b⁻¹*z 10*z 2 - 4*b⁻¹*z 2*z 6 - 3*s⁻¹*z 4^2)/4) * eq2 +
    (-(4*a*b^2*b⁻¹*s⁻¹*z 2*z 3 + 4*a*b*g*b⁻¹*s⁻¹*z 2*z 3 + 8*a*b*b⁻¹*s⁻¹*z 2*z 3 +
      4*a*b*s⁻¹*z 2*z 3 + 8*a*g*b⁻¹*s⁻¹*z 2*z 3 + 4*a*g*s⁻¹*z 2*z 3 + 4*a*b⁻¹*s⁻¹*z 2*z 3 -
      4*a*b⁻¹*z 2*z 3 + 8*a*s⁻¹*z 2*z 3 + 4*b^2*b⁻¹*s⁻¹*z 10*z 2 + 4*b^2*b⁻¹*s⁻¹*z 2*z 6 +
      4*b*g*b⁻¹*s⁻¹*z 10*z 2 + 4*b*g*b⁻¹*s⁻¹*z 2*z 6 + 8*b*b⁻¹*s⁻¹*z 10*z 2 +
      8*b*b⁻¹*s⁻¹*z 2*z 6 + 4*b*s⁻¹*z 10*z 2 + 4*b*s⁻¹*z 2*z 6 + 8*g*b⁻¹*s⁻¹*z 10*z 2 +
      8*g*b⁻¹*s⁻¹*z 2*z 6 + 4*g*s⁻¹*z 10*z 2 + 4*g*s⁻¹*z 2*z 6 + 4*b⁻¹*s⁻¹*z 10*z 2 +
      4*b⁻¹*s⁻¹*z 2*z 6 - 4*b⁻¹*z 10*z 2 - 4*b⁻¹*z 2*z 6 + 8*s⁻¹*z 10*z 2 + 8*s⁻¹*z 2*z 6 -
      3*s⁻¹*z 4^2)/4) * (mul_inv_cancel₀ un) +
    (-(4*a*g*b⁻¹^2*z 2*z 3 + 4*a*b⁻¹*z 2*z 3 + 4*a*z 2*z 3 + 4*g*b⁻¹^2*z 10*z 2 +
      4*g*b⁻¹^2*z 2*z 6 + 4*b⁻¹*z 10*z 2 + 4*b⁻¹*z 2*z 6 - 3*b⁻¹*z 4^2 + 4*z 10*z 2 +
      4*z 2*z 6)/4) * (mul_inv_cancel₀ spec.s0) +
    (s⁻¹*(4*a*g*b⁻¹^2*z 2*z 3 + 4*a*b⁻¹*z 2*z 3 + 4*a*z 2*z 3 + 4*g*b⁻¹^2*z 10*z 2 +
      4*g*b⁻¹^2*z 2*z 6 + 4*b⁻¹*z 10*z 2 + 4*b⁻¹*z 2*z 6 - 3*b⁻¹*z 4^2 + 4*z 10*z 2 +
      4*z 2*z 6)/4) * (eq1 + eq2) +
    (s⁻¹*(4*a*g*b⁻¹*z 2*z 3 + 4*a*z 2*z 3 + 4*g*b⁻¹*z 10*z 2 + 4*g*b⁻¹*z 2*z 6 + 4*z 10*z 2 +
      4*z 2*z 6 - 3*z 4^2)/4) * (mul_inv_cancel₀ un)

end
end Ericksen.AppendixJ.Quadratic
