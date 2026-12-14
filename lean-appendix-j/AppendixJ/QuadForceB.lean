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

theorem forceB :
    quad a z (seedB s u) =
      qb (gap s u) (Pivot.scale s u) z := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp only [seedB,map_add,map_smul]
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,quad_y,var_mul,base_b,var_b,bracket_lin spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff]]
  simp only [show Pivot.scale s u-1 = (s-u)/(u-1) by unfold Pivot.scale; field_simp,div_div_eq_mul_div]
  simp [labelPart,labelIndex,finProdFinEquiv,
    qb,gap,Pivot.scale,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl]
  simp only [show 1-u = -(u-1) by ring,neg_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
  generalize eq1 : s - u = g at ne ⊢
  generalize eq2 : u - 1 = b at un ⊢
  generalize eq3 : s - 1 = d at sn ⊢
  ring_nf
  linear_combination
    (-2*a*b*d*g⁻¹^2*s⁻¹*s*u*z 1*z 8 - 2*a*b*g*d⁻¹*g⁻¹*s⁻¹*s*z 1*z 8 - 4*a*b*d⁻¹*g⁻¹*s*z 3*z 4 +
      4*a*b*d⁻¹*g⁻¹*z 3*z 4 + 2*a*d^2*b⁻¹*g⁻¹*s⁻¹*u*z 3*z 4 + 2*a*d*b⁻¹*d⁻¹*s⁻¹*s*z 2*z 3 -
      2*a*d*b⁻¹*d⁻¹*s⁻¹*u^2*z 2*z 3 - 2*a*d*d⁻¹*z 3*z 6 - 2*a*g^2*b⁻¹*d⁻¹*s⁻¹*z 2*z 3 -
      2*a*g*b⁻¹*g⁻¹*s⁻¹*s*u*z 3*z 4 + 2*a*g*b⁻¹*g⁻¹*s⁻¹*z 3*z 4 + 2*a*g*g⁻¹*z 3*z 6 -
      2*a*d⁻¹*s*z 6*z 7 + 2*a*d⁻¹*z 6*z 7 + 4*a*g⁻¹*s*z 3*z 6 - 4*a*g⁻¹*u*z 3*z 6 -
      2*b*d*g⁻¹^2*s⁻¹*s*u*z 0*z 8 + b*d*g⁻¹^2*s⁻¹*s*u*z 2*z 6 - 2*b*g*d⁻¹*g⁻¹*s⁻¹*s*z 0*z 8 +
      b*g*d⁻¹*g⁻¹*s⁻¹*s*z 2*z 6 - 4*b*d⁻¹*g⁻¹*s*z 11*z 3 - 4*b*d⁻¹*g⁻¹*s*z 3*z 7 +
      4*b*d⁻¹*g⁻¹*z 11*z 3 + 4*b*d⁻¹*g⁻¹*z 3*z 7 + 2*d^2*b⁻¹*g⁻¹*s⁻¹*u*z 10*z 4 +
      2*d^2*b⁻¹*g⁻¹*s⁻¹*u*z 4*z 6 - d^2*g⁻¹^2*s⁻¹*s*u*z 6^2/2 - d*g*d⁻¹*g⁻¹*s⁻¹*s*z 6^2/2 +
      2*d*b⁻¹*d⁻¹*s⁻¹*s*z 10*z 2 + 2*d*b⁻¹*d⁻¹*s⁻¹*s*z 2*z 6 - 2*d*b⁻¹*d⁻¹*s⁻¹*u^2*z 10*z 2 -
      2*d*b⁻¹*d⁻¹*s⁻¹*u^2*z 2*z 6 + 3*d*d⁻¹*s⁻¹*z 4^2/2 - 2*d*d⁻¹*z 0*z 13 -
      2*d*d⁻¹*z 10*z 6 + d*d⁻¹*z 13*z 8 - 2*d*d⁻¹*z 6^2 + d*g⁻¹^2*s⁻¹*s*u*z 2^2/2 -
      3*d*g⁻¹^2*s⁻¹*s*u*z 4^2/2 - d*g⁻¹^2*s⁻¹*u^3*z 2^2/2 + 3*d*g⁻¹^2*s⁻¹*u*z 4^2/2 -
      4*d*g⁻¹*s⁻¹*u*z 1*z 5 + d*g⁻¹*s⁻¹*u*z 2*z 4 + 2*d*g⁻¹*s⁻¹*u*z 5^2 - 2*g^2*b⁻¹*d⁻¹*s⁻¹*z 10*z 2 -
      2*g^2*b⁻¹*d⁻¹*s⁻¹*z 2*z 6 - 2*g*b⁻¹*g⁻¹*s⁻¹*s*u*z 10*z 4 - 2*g*b⁻¹*g⁻¹*s⁻¹*s*u*z 4*z 6 +
      2*g*b⁻¹*g⁻¹*s⁻¹*z 10*z 4 + 2*g*b⁻¹*g⁻¹*s⁻¹*z 4*z 6 + g*d⁻¹*g⁻¹*s⁻¹*s*z 2^2/2 -
      3*g*d⁻¹*g⁻¹*s⁻¹*s*z 4^2/2 - g*d⁻¹*g⁻¹*s⁻¹*u^2*z 2^2/2 + 3*g*d⁻¹*g⁻¹*s⁻¹*z 4^2/2 +
      2*g*g⁻¹*z 0*z 13 + 2*g*g⁻¹*z 10*z 6 - 2*g*g⁻¹*z 13*z 8 + 2*g*g⁻¹*z 6^2 -
      d⁻¹*s⁻¹*s*z 2^2/2 + d⁻¹*s⁻¹*u^2*z 2^2/2 - 2*d⁻¹*s*z 10*z 6 + 5*d⁻¹*s*z 6^2/2 +
      2*d⁻¹*z 10*z 6 - 5*d⁻¹*z 6^2/2 + 2*g⁻¹*s⁻¹*s*u*z 4^2 - 2*g⁻¹*s⁻¹*z 4^2 +
      6*g⁻¹*s*z 6^2 - 6*g⁻¹*u*z 6^2) * (mul_inv_cancel₀ un) +
    (-(4*a*b*d*g⁻¹^2*u*z 1*z 8 + 4*a*b*g*d⁻¹*g⁻¹*z 1*z 8 - 4*a*d*b⁻¹*d⁻¹*z 2*z 3 +
      4*a*g*b⁻¹*g⁻¹*u*z 3*z 4 + 4*b*d*g⁻¹^2*u*z 0*z 8 - 2*b*d*g⁻¹^2*u*z 2*z 6 +
      4*b*g*d⁻¹*g⁻¹*z 0*z 8 - 2*b*g*d⁻¹*g⁻¹*z 2*z 6 + d^2*g⁻¹^2*u*z 6^2 + d*g*d⁻¹*g⁻¹*z 6^2 -
      4*d*b⁻¹*d⁻¹*z 10*z 2 - 4*d*b⁻¹*d⁻¹*z 2*z 6 - d*g⁻¹^2*u*z 2^2 + 3*d*g⁻¹^2*u*z 4^2 +
      4*g*b⁻¹*g⁻¹*u*z 10*z 4 + 4*g*b⁻¹*g⁻¹*u*z 4*z 6 - g*d⁻¹*g⁻¹*z 2^2 + 3*g*d⁻¹*g⁻¹*z 4^2 +
      b⁻¹*g⁻¹*u^2*z 4^2 - b⁻¹*g⁻¹*u*z 4^2 + d⁻¹*z 2^2 - 4*g⁻¹*u*z 4^2)/2) * (mul_inv_cancel₀ spec.s0) +
    (-(4*a*b*d⁻¹*z 1*z 8 - 4*a*b⁻¹*s⁻¹*z 3*z 4 + 4*a*b⁻¹*u*z 3*z 4 - 4*a*z 3*z 6 +
      4*b*d⁻¹*z 0*z 8 - 2*b*d⁻¹*z 2*z 6 + d*d⁻¹*z 6^2 + b⁻¹*s⁻¹*u^2*z 2^2 - b⁻¹*s⁻¹*u*z 2^2 -
      4*b⁻¹*s⁻¹*z 10*z 4 - 4*b⁻¹*s⁻¹*z 4*z 6 + 4*b⁻¹*u*z 0*z 13 + 4*b⁻¹*u*z 10*z 4 +
      4*b⁻¹*u*z 4*z 6 - 4*b⁻¹*z 0*z 13 + d⁻¹*s⁻¹*u^2*z 2^2 - 3*d⁻¹*s⁻¹*z 4^2 -
      d⁻¹*z 2^2 + 3*d⁻¹*z 4^2 - 4*z 0*z 13 - 4*z 10*z 6 + 4*z 13*z 8 - 4*z 6^2)/2) * (mul_inv_cancel₀ ne) +
    (-(8*a*b*g⁻¹*z 4*z 7 + 4*a*b⁻¹*s⁻¹*u^2*z 2*z 3 - 4*a*b⁻¹*z 2*z 3 + 4*a*z 3*z 6 +
      8*b*g⁻¹*z 11*z 7 + 8*b*g⁻¹*z 7^2 + 4*b⁻¹*s⁻¹*u^2*z 10*z 2 + 4*b⁻¹*s⁻¹*u^2*z 2*z 6 -
      4*b⁻¹*z 10*z 2 - 4*b⁻¹*z 2*z 6 - 3*s⁻¹*z 4^2 + 4*z 0*z 13 + 4*z 10*z 6 -
      2*z 13*z 8 + 5*z 6^2)/2) * (mul_inv_cancel₀ sn) +
    (-g⁻¹*u*(4*a*d*b⁻¹*s⁻¹*z 3*z 4 + 4*a*b⁻¹*s⁻¹*s*z 3*z 4 - 4*a*b⁻¹*s⁻¹*z 3*z 4 +
      4*d*b⁻¹*s⁻¹*z 10*z 4 + 4*d*b⁻¹*s⁻¹*z 4*z 6 - d*g⁻¹*z 6^2 + 4*b⁻¹*s⁻¹*s*z 10*z 4 +
      4*b⁻¹*s⁻¹*s*z 4*z 6 + 8*b⁻¹*s⁻¹*u*z 1*z 5 - 2*b⁻¹*s⁻¹*u*z 2*z 4 - 4*b⁻¹*s⁻¹*u*z 5^2 -
      8*b⁻¹*s⁻¹*z 1*z 5 - 4*b⁻¹*s⁻¹*z 10*z 4 + 2*b⁻¹*s⁻¹*z 2*z 4 - 4*b⁻¹*s⁻¹*z 4*z 6 +
      4*b⁻¹*s⁻¹*z 5^2 - g⁻¹*s⁻¹*u^2*z 2^2 + 3*g⁻¹*s⁻¹*z 4^2 - g⁻¹*s*z 6^2 + g⁻¹*z 2^2 -
      3*g⁻¹*z 4^2 + g⁻¹*z 6^2 - 8*s⁻¹*z 1*z 5 + 2*s⁻¹*z 2*z 4 + 4*s⁻¹*z 5^2)/2) * eq3 +
    ((-8*a*b*d⁻¹*g⁻¹*z 3*z 4 + 4*a*g*b⁻¹*g⁻¹*s⁻¹*u*z 3*z 4 + 4*a*b⁻¹*g⁻¹*s⁻¹*s*u*z 3*z 4 +
      4*a*b⁻¹*g⁻¹*s⁻¹*u^2*z 3*z 4 - 8*a*b⁻¹*g⁻¹*s⁻¹*u*z 3*z 4 - 8*a*b⁻¹*g⁻¹*u*z 3*z 6 +
      8*a*b⁻¹*g⁻¹*z 3*z 6 - 4*a*d⁻¹*z 6*z 7 + 8*a*g⁻¹*z 3*z 6 + b*g*g⁻¹^2*z 6^2 -
      8*b*d⁻¹*g⁻¹*z 11*z 3 - 8*b*d⁻¹*g⁻¹*z 3*z 7 + b*g⁻¹^2*s*z 6^2 + b*g⁻¹^2*u*z 6^2 +
      4*g*b⁻¹*g⁻¹*s⁻¹*u*z 10*z 4 + 4*g*b⁻¹*g⁻¹*s⁻¹*u*z 4*z 6 - g*g⁻¹^2*u*z 6^2 +
      4*b⁻¹*g⁻¹*s⁻¹*s*u*z 10*z 4 + 4*b⁻¹*g⁻¹*s⁻¹*s*u*z 4*z 6 + 8*b⁻¹*g⁻¹*s⁻¹*u^2*z 1*z 5 +
      4*b⁻¹*g⁻¹*s⁻¹*u^2*z 10*z 4 - 2*b⁻¹*g⁻¹*s⁻¹*u^2*z 2*z 4 + 4*b⁻¹*g⁻¹*s⁻¹*u^2*z 4*z 6 -
      4*b⁻¹*g⁻¹*s⁻¹*u^2*z 5^2 - 8*b⁻¹*g⁻¹*s⁻¹*u*z 1*z 5 - 8*b⁻¹*g⁻¹*s⁻¹*u*z 10*z 4 +
      2*b⁻¹*g⁻¹*s⁻¹*u*z 2*z 4 - 8*b⁻¹*g⁻¹*s⁻¹*u*z 4*z 6 + 4*b⁻¹*g⁻¹*s⁻¹*u*z 5^2 -
      3*b⁻¹*g⁻¹*u*z 6^2 + 3*b⁻¹*g⁻¹*z 6^2 - 4*d⁻¹*z 10*z 6 + 5*d⁻¹*z 6^2 - g⁻¹^2*s⁻¹*u^3*z 2^2 +
      3*g⁻¹^2*s⁻¹*u*z 4^2 - g⁻¹^2*s*u*z 6^2 - g⁻¹^2*u^2*z 6^2 + g⁻¹^2*u*z 2^2 -
      3*g⁻¹^2*u*z 4^2 + 2*g⁻¹^2*u*z 6^2 - 8*g⁻¹*s⁻¹*u*z 1*z 5 + 2*g⁻¹*s⁻¹*u*z 2*z 4 +
      4*g⁻¹*s⁻¹*u*z 5^2 + 12*g⁻¹*z 6^2)/2) * eq1 +
    (2*a*b^2*b⁻¹*g⁻¹*s⁻¹*z 3*z 4 + 4*a*b*g*b⁻¹*g⁻¹*s⁻¹*z 3*z 4 + 2*a*b*b⁻¹*g⁻¹*s⁻¹*u*z 3*z 4 -
      2*a*b*b⁻¹*s⁻¹*z 2*z 3 - 4*a*b*d⁻¹*g⁻¹*z 3*z 4 + 2*a*g^2*b⁻¹*g⁻¹*s⁻¹*z 3*z 4 +
      4*a*g*b⁻¹*g⁻¹*s⁻¹*u*z 3*z 4 - 4*a*g*b⁻¹*g⁻¹*z 3*z 6 + 2*a*b⁻¹*g⁻¹*s⁻¹*u^2*z 3*z 4 -
      2*a*b⁻¹*g⁻¹*s⁻¹*u*z 3*z 4 - 2*a*b⁻¹*s⁻¹*u*z 2*z 3 - 2*a*b⁻¹*s⁻¹*z 2*z 3 -
      2*a*b⁻¹*z 3*z 4 - 2*a*d⁻¹*z 6*z 7 + 4*a*g⁻¹*z 4*z 7 - b^3*g⁻¹^2*s⁻¹*z 2^2/2 -
      b^2*g*g⁻¹^2*s⁻¹*z 2^2/2 + 4*b^2*b⁻¹*g⁻¹*s⁻¹*z 1*z 5 + 2*b^2*b⁻¹*g⁻¹*s⁻¹*z 10*z 4 -
      b^2*b⁻¹*g⁻¹*s⁻¹*z 2*z 4 + 2*b^2*b⁻¹*g⁻¹*s⁻¹*z 4*z 6 - 2*b^2*b⁻¹*g⁻¹*s⁻¹*z 5^2 -
      b^2*g⁻¹^2*s⁻¹*u*z 2^2/2 - b^2*g⁻¹^2*s⁻¹*z 2^2 + b^2*g⁻¹^2*z 2^2/2 + 4*b*g*b⁻¹*g⁻¹*s⁻¹*z 1*z 5 +
      4*b*g*b⁻¹*g⁻¹*s⁻¹*z 10*z 4 - b*g*b⁻¹*g⁻¹*s⁻¹*z 2*z 4 + 4*b*g*b⁻¹*g⁻¹*s⁻¹*z 4*z 6 -
      2*b*g*b⁻¹*g⁻¹*s⁻¹*z 5^2 - b*g*g⁻¹^2*s⁻¹*u*z 2^2/2 - b*g*g⁻¹^2*s⁻¹*z 2^2 +
      4*b*b⁻¹*g⁻¹*s⁻¹*u*z 1*z 5 + 2*b*b⁻¹*g⁻¹*s⁻¹*u*z 10*z 4 - b*b⁻¹*g⁻¹*s⁻¹*u*z 2*z 4 +
      2*b*b⁻¹*g⁻¹*s⁻¹*u*z 4*z 6 - 2*b*b⁻¹*g⁻¹*s⁻¹*u*z 5^2 - b*b⁻¹*g⁻¹*z 4^2/2 -
      2*b*b⁻¹*s⁻¹*z 10*z 2 - b*b⁻¹*s⁻¹*z 2^2/2 - 2*b*b⁻¹*s⁻¹*z 2*z 6 - 4*b*d⁻¹*g⁻¹*z 11*z 3 -
      4*b*d⁻¹*g⁻¹*z 3*z 7 - b*g⁻¹^2*s⁻¹*u^2*z 2^2/2 - b*g⁻¹^2*s⁻¹*u*z 2^2/2 -
      b*g⁻¹^2*s⁻¹*z 2^2/2 + 3*b*g⁻¹^2*s⁻¹*z 4^2/2 + b*g⁻¹^2*z 2^2/2 - 4*b*g⁻¹*s⁻¹*z 1*z 5 +
      b*g⁻¹*s⁻¹*z 2*z 4 + 2*b*g⁻¹*s⁻¹*z 5^2 + 2*g^2*b⁻¹*g⁻¹*s⁻¹*z 10*z 4 + 2*g^2*b⁻¹*g⁻¹*s⁻¹*z 4*z 6 -
      g^2*g⁻¹^2*z 6^2/2 + 4*g*b⁻¹*g⁻¹*s⁻¹*u*z 1*z 5 + 4*g*b⁻¹*g⁻¹*s⁻¹*u*z 10*z 4 -
      g*b⁻¹*g⁻¹*s⁻¹*u*z 2*z 4 + 4*g*b⁻¹*g⁻¹*s⁻¹*u*z 4*z 6 - 2*g*b⁻¹*g⁻¹*s⁻¹*u*z 5^2 -
      3*g*b⁻¹*g⁻¹*z 6^2/2 - g*g⁻¹^2*s⁻¹*u^2*z 2^2/2 - g*g⁻¹^2*s⁻¹*u*z 2^2/2 -
      g*g⁻¹^2*s⁻¹*z 2^2/2 + 3*g*g⁻¹^2*s⁻¹*z 4^2/2 - g*g⁻¹^2*u*z 6^2 + g*g⁻¹^2*z 2^2/2 -
      3*g*g⁻¹^2*z 4^2/2 - 4*g*g⁻¹*s⁻¹*z 1*z 5 + g*g⁻¹*s⁻¹*z 2*z 4 + 2*g*g⁻¹*s⁻¹*z 5^2 +
      4*b⁻¹*g⁻¹*s⁻¹*u^2*z 1*z 5 + 2*b⁻¹*g⁻¹*s⁻¹*u^2*z 10*z 4 - b⁻¹*g⁻¹*s⁻¹*u^2*z 2*z 4 +
      2*b⁻¹*g⁻¹*s⁻¹*u^2*z 4*z 6 - 2*b⁻¹*g⁻¹*s⁻¹*u^2*z 5^2 - 4*b⁻¹*g⁻¹*s⁻¹*u*z 1*z 5 -
      2*b⁻¹*g⁻¹*s⁻¹*u*z 10*z 4 + b⁻¹*g⁻¹*s⁻¹*u*z 2*z 4 - 2*b⁻¹*g⁻¹*s⁻¹*u*z 4*z 6 +
      2*b⁻¹*g⁻¹*s⁻¹*u*z 5^2 + b⁻¹*g⁻¹*s⁻¹*z 4^2/2 - b⁻¹*g⁻¹*u*z 4^2/2 - 2*b⁻¹*s⁻¹*u*z 10*z 2 -
      b⁻¹*s⁻¹*u*z 2^2/2 - 2*b⁻¹*s⁻¹*u*z 2*z 6 - 2*b⁻¹*s⁻¹*z 10*z 2 - 2*b⁻¹*s⁻¹*z 2*z 6 -
      2*b⁻¹*z 0*z 13 - 2*b⁻¹*z 10*z 4 - 2*b⁻¹*z 4*z 6 - 2*d⁻¹*z 10*z 6 + 5*d⁻¹*z 6^2/2 -
      g⁻¹^2*s⁻¹*u^3*z 2^2/2 + 3*g⁻¹^2*s⁻¹*u*z 4^2/2 - g⁻¹^2*u^2*z 6^2/2 + g⁻¹^2*u*z 2^2/2 -
      3*g⁻¹^2*u*z 4^2/2 + g⁻¹^2*u*z 6^2/2 - 4*g⁻¹*s⁻¹*u*z 1*z 5 + g⁻¹*s⁻¹*u*z 2*z 4 +
      2*g⁻¹*s⁻¹*u*z 5^2 - 2*g⁻¹*z 10*z 4 - 2*g⁻¹*z 11*z 7 + 2*g⁻¹*z 12*z 7 +
      2*g⁻¹*z 4^2 + g⁻¹*z 4*z 6 + 2*g⁻¹*z 7^2) * eq2 +
    (-(-4*a*b^2*g⁻¹*s⁻¹*z 3*z 4 - 8*a*b*g*g⁻¹*s⁻¹*z 3*z 4 - 4*a*b*g⁻¹*s⁻¹*z 3*z 4 +
      4*a*b*s⁻¹*z 2*z 3 - 4*a*g^2*g⁻¹*s⁻¹*z 3*z 4 - 8*a*g*g⁻¹*s⁻¹*z 3*z 4 + 8*a*g*g⁻¹*z 3*z 6 +
      8*a*s⁻¹*z 2*z 3 + 4*a*z 3*z 4 - 8*b^2*g⁻¹*s⁻¹*z 1*z 5 - 4*b^2*g⁻¹*s⁻¹*z 10*z 4 +
      2*b^2*g⁻¹*s⁻¹*z 2*z 4 - 4*b^2*g⁻¹*s⁻¹*z 4*z 6 + 4*b^2*g⁻¹*s⁻¹*z 5^2 - 8*b*g*g⁻¹*s⁻¹*z 1*z 5 -
      8*b*g*g⁻¹*s⁻¹*z 10*z 4 + 2*b*g*g⁻¹*s⁻¹*z 2*z 4 - 8*b*g*g⁻¹*s⁻¹*z 4*z 6 +
      4*b*g*g⁻¹*s⁻¹*z 5^2 - 8*b*g⁻¹*s⁻¹*z 1*z 5 - 4*b*g⁻¹*s⁻¹*z 10*z 4 + 2*b*g⁻¹*s⁻¹*z 2*z 4 -
      4*b*g⁻¹*s⁻¹*z 4*z 6 + 4*b*g⁻¹*s⁻¹*z 5^2 + b*g⁻¹*z 4^2 + 4*b*s⁻¹*z 10*z 2 +
      b*s⁻¹*z 2^2 + 4*b*s⁻¹*z 2*z 6 - 4*g^2*g⁻¹*s⁻¹*z 10*z 4 - 4*g^2*g⁻¹*s⁻¹*z 4*z 6 -
      8*g*g⁻¹*s⁻¹*z 1*z 5 - 8*g*g⁻¹*s⁻¹*z 10*z 4 + 2*g*g⁻¹*s⁻¹*z 2*z 4 - 8*g*g⁻¹*s⁻¹*z 4*z 6 +
      4*g*g⁻¹*s⁻¹*z 5^2 + 3*g*g⁻¹*z 6^2 - g⁻¹*s⁻¹*z 4^2 + g⁻¹*z 4^2 + 8*s⁻¹*z 10*z 2 +
      s⁻¹*z 2^2 + 8*s⁻¹*z 2*z 6 + 4*z 0*z 13 + 4*z 10*z 4 + 4*z 4*z 6)/2) * (mul_inv_cancel₀ un) +
    (-(8*a*b*d⁻¹*z 3*z 4 - 8*a*b*s⁻¹*z 3*z 4 - 4*a*g*b⁻¹*s⁻¹*z 3*z 4 - 4*a*g*s⁻¹*z 3*z 4 -
      8*a*s⁻¹*z 3*z 4 + b^3*g⁻¹*s⁻¹*z 2^2 + 3*b^2*g⁻¹*s⁻¹*z 2^2 + 8*b*d⁻¹*z 11*z 3 +
      8*b*d⁻¹*z 3*z 7 + 3*b*g⁻¹*s⁻¹*z 2^2 - 3*b*g⁻¹*s⁻¹*z 4^2 - b*g⁻¹*z 2^2 +
      3*b*g⁻¹*z 4^2 - 8*b*s⁻¹*z 10*z 4 - 8*b*s⁻¹*z 4*z 6 - 4*g*b⁻¹*s⁻¹*z 10*z 4 -
      4*g*b⁻¹*s⁻¹*z 4*z 6 + g*g⁻¹*z 6^2 - 4*g*s⁻¹*z 10*z 4 - 4*g*s⁻¹*z 4*z 6 +
      g⁻¹*s⁻¹*z 2^2 - 3*g⁻¹*s⁻¹*z 4^2 - g⁻¹*z 2^2 + 3*g⁻¹*z 4^2 - 8*s⁻¹*z 10*z 4 -
      8*s⁻¹*z 4*z 6 - 8*z 6^2)/2) * (mul_inv_cancel₀ ne) +
    (-(-8*a*b^2*d⁻¹*g⁻¹*z 3*z 4 + 4*a*b*d⁻¹*z 2*z 3 - 8*a*b*d⁻¹*z 3*z 4 - 4*a*b*d⁻¹*z 6*z 7 +
      4*a*b*g⁻¹*z 3*z 4 - 4*a*g*d⁻¹*z 6*z 7 + 4*a*b⁻¹*z 2*z 3 - 4*a*b⁻¹*z 3*z 4 -
      4*a*z 3*z 4 + 4*a*z 6*z 7 + b^3*g⁻¹^2*z 2^2 - 8*b^2*d⁻¹*g⁻¹*z 11*z 3 -
      8*b^2*d⁻¹*g⁻¹*z 3*z 7 + 2*b^2*g⁻¹^2*z 2^2 + 4*b*d⁻¹*z 10*z 2 - 4*b*d⁻¹*z 10*z 6 -
      8*b*d⁻¹*z 11*z 3 + 4*b*d⁻¹*z 2*z 6 - 8*b*d⁻¹*z 3*z 7 + 5*b*d⁻¹*z 6^2 +
      b*g⁻¹^2*z 2^2 - 3*b*g⁻¹^2*z 4^2 - 4*b*g⁻¹*z 10*z 4 + 8*b*g⁻¹*z 11*z 3 +
      b*g⁻¹*z 2^2 + 8*b*g⁻¹*z 3*z 7 - 4*b*g⁻¹*z 4*z 6 - 4*g*d⁻¹*z 10*z 6 + 5*g*d⁻¹*z 6^2 +
      4*b⁻¹*z 10*z 2 - 4*b⁻¹*z 10*z 4 + 4*b⁻¹*z 2*z 6 - 4*b⁻¹*z 4*z 6 - 3*d⁻¹*z 4^2 +
      g⁻¹*z 2^2 - 4*z 10*z 4 + 4*z 10*z 6 - 4*z 4*z 6 - 5*z 6^2)/2) * (mul_inv_cancel₀ spec.s0) +
    (s⁻¹*(-8*a*b^2*d⁻¹*g⁻¹*z 3*z 4 + 4*a*b*d⁻¹*z 2*z 3 - 8*a*b*d⁻¹*z 3*z 4 - 4*a*b*d⁻¹*z 6*z 7 +
      4*a*b*g⁻¹*z 3*z 4 - 4*a*g*d⁻¹*z 6*z 7 + 4*a*b⁻¹*z 2*z 3 - 4*a*b⁻¹*z 3*z 4 -
      4*a*z 3*z 4 + 4*a*z 6*z 7 + b^3*g⁻¹^2*z 2^2 - 8*b^2*d⁻¹*g⁻¹*z 11*z 3 -
      8*b^2*d⁻¹*g⁻¹*z 3*z 7 + 2*b^2*g⁻¹^2*z 2^2 + 4*b*d⁻¹*z 10*z 2 - 4*b*d⁻¹*z 10*z 6 -
      8*b*d⁻¹*z 11*z 3 + 4*b*d⁻¹*z 2*z 6 - 8*b*d⁻¹*z 3*z 7 + 5*b*d⁻¹*z 6^2 +
      b*g⁻¹^2*z 2^2 - 3*b*g⁻¹^2*z 4^2 - 4*b*g⁻¹*z 10*z 4 + 8*b*g⁻¹*z 11*z 3 +
      b*g⁻¹*z 2^2 + 8*b*g⁻¹*z 3*z 7 - 4*b*g⁻¹*z 4*z 6 - 4*g*d⁻¹*z 10*z 6 + 5*g*d⁻¹*z 6^2 +
      4*b⁻¹*z 10*z 2 - 4*b⁻¹*z 10*z 4 + 4*b⁻¹*z 2*z 6 - 4*b⁻¹*z 4*z 6 - 3*d⁻¹*z 4^2 +
      g⁻¹*z 2^2 - 4*z 10*z 4 + 4*z 10*z 6 - 4*z 4*z 6 - 5*z 6^2)/2) * (eq1 +
      eq2) +
    (2*s⁻¹*(z 2 - z 4)*(a*z 3 + z 10 + z 6)) * (mul_inv_cancel₀ un) +
    (s⁻¹*(-8*a*b^2*d⁻¹*z 3*z 4 + 4*a*b*z 3*z 4 + b^3*g⁻¹*z 2^2 - 8*b^2*d⁻¹*z 11*z 3 -
      8*b^2*d⁻¹*z 3*z 7 + 2*b^2*g⁻¹*z 2^2 + b*g⁻¹*z 2^2 - 3*b*g⁻¹*z 4^2 - 4*b*z 10*z 4 +
      8*b*z 11*z 3 + b*z 2^2 + 8*b*z 3*z 7 - 4*b*z 4*z 6 + z 2^2)/2) * (mul_inv_cancel₀ ne) +
    (s⁻¹*(-8*a*b^2*g⁻¹*z 3*z 4 - 8*a*b*g⁻¹*z 3*z 4 + 4*a*b*z 2*z 3 - 8*a*b*z 3*z 4 -
      4*a*b*z 6*z 7 - 4*a*g*b⁻¹*z 2*z 3 - 4*a*g*z 6*z 7 + 4*a*z 2*z 3 - 4*a*z 6*z 7 -
      8*b^2*g⁻¹*z 11*z 3 - 8*b^2*g⁻¹*z 3*z 7 - 8*b*g⁻¹*z 11*z 3 - 8*b*g⁻¹*z 3*z 7 +
      4*b*z 10*z 2 - 4*b*z 10*z 6 - 8*b*z 11*z 3 + 4*b*z 2*z 6 - 8*b*z 3*z 7 +
      5*b*z 6^2 - 4*g*b⁻¹*z 10*z 2 - 4*g*b⁻¹*z 2*z 6 - 4*g*z 10*z 6 + 5*g*z 6^2 +
      4*z 10*z 2 - 4*z 10*z 6 + 4*z 2*z 6 - 3*z 4^2 + 5*z 6^2)/2) * (mul_inv_cancel₀ sn) +
    (-d⁻¹*s⁻¹*(-8*a*b^2*g⁻¹*z 3*z 4 - 8*a*b*g⁻¹*z 3*z 4 + 4*a*b*z 2*z 3 - 8*a*b*z 3*z 4 -
      4*a*b*z 6*z 7 - 4*a*g*b⁻¹*z 2*z 3 - 4*a*g*z 6*z 7 + 4*a*z 2*z 3 - 4*a*z 6*z 7 -
      8*b^2*g⁻¹*z 11*z 3 - 8*b^2*g⁻¹*z 3*z 7 - 8*b*g⁻¹*z 11*z 3 - 8*b*g⁻¹*z 3*z 7 +
      4*b*z 10*z 2 - 4*b*z 10*z 6 - 8*b*z 11*z 3 + 4*b*z 2*z 6 - 8*b*z 3*z 7 +
      5*b*z 6^2 - 4*g*b⁻¹*z 10*z 2 - 4*g*b⁻¹*z 2*z 6 - 4*g*z 10*z 6 + 5*g*z 6^2 +
      4*z 10*z 2 - 4*z 10*z 6 + 4*z 2*z 6 - 3*z 4^2 + 5*z 6^2)/2) * (eq1 + eq2 -
      eq3) +
    (2*g*d⁻¹*s⁻¹*z 2*(a*z 3 + z 10 + z 6)) * (mul_inv_cancel₀ un) +
    (4*b*d⁻¹*s⁻¹*z 3*(b + 1)*(a*z 4 + z 11 + z 7)) * (mul_inv_cancel₀ ne)

end
end Ericksen.AppendixJ.Quadratic
