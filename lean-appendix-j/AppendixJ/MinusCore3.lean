import AppendixJ.MinusUncut
import AppendixJ.QuadPass

namespace Ericksen.AppendixJ.Minus
open Quadratic MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

def core3 (s u : ℂ) :=
  forceAt (metric s u) bx qx 20 + (2*Pivot.scale s u/(Pivot.scale s u-1) : ℂ) • forceAt (metric s u) bx qx 16

theorem reduce3 (r : ℂ) (R : Fin 27 → P) (t : Fin 2 → P) :
    lower r R t 6 = R 20 + (2*(-r)/((-r)-1) : ℂ) • R 16 := by
  dsimp [lower,lowerIndex,curlRows,pairAt,left,right,symbolCurl,labelIndex,
    finProdFinEquiv,labelSymbol,restore]
  rw [show -r-1 = -(r+1) by ring]
  simp only [div_neg]
  module

theorem as3 (s u : ℂ) : source s u 3 = core3 s u := by
  change lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 6 = _
  rw [reduce3,scale_eq]
  rfl

theorem gradeCore3 (s u : ℂ) : dilation (core3 s u) = (3:ℂ) • core3 s u := by
  simp only [core3,map_add,dsmul,grade_r,smul_add,smul_comm (3:ℂ)]

variable (spec : Angle.Simple s u)
include spec

theorem readCore3 (a : ℂ) (z : V) :
    quad a z (core3 s u) =
      Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp only [core3,map_add,map_smul]
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,quad_y,var_mul,base_b,var_b,bracket_lin spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, Jet.diff x y 0 = 0 from by simp [Jet.diff]]
  simp only [show Pivot.scale s u-1 = (s-u)/(u-1) by unfold Pivot.scale; field_simp,div_div_eq_mul_div]
  simp [labelPart,labelIndex,finProdFinEquiv,
    qb,gap,Pivot.scale,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl]
  simp only [show 1-u = -(u-1) by ring]
  simp only [neg_inv,div_eq_mul_inv,mul_inv_rev,inv_inv]
  generalize eq1 : s - u = g at ne ⊢
  generalize eq2 : u - 1 = b at un ⊢
  generalize eq3 : s - 1 = d at sn ⊢
  ring_nf
  linear_combination
    (-2*b⁻¹^3*g⁻¹*a*b*d*g*u*z 3*z 4 - 2*b⁻¹^3*g⁻¹*b*d*g*u*z 10*z 4 - 2*b⁻¹^3*g⁻¹*b*d*g*u*z
      4*z 6 - 2*b⁻¹^2*g⁻¹^2*a*b^2*d^2*u*z 1*z 8 - 2*b⁻¹^2*g⁻¹^2*b^2*d^2*u*z 0*z 8 +
      b⁻¹^2*g⁻¹^2*b^2*d^2*u*z 2*z 6 - b⁻¹^2*g⁻¹^2*b*d^3*u*z 6^2/2 + b⁻¹^2*g⁻¹^2*b*d^2*u*z
      2^2/2 - 3*b⁻¹^2*g⁻¹^2*b*d^2*u*z 4^2/2 + 2*b⁻¹^2*g⁻¹*b*d*u*z 4^2 + 2*b⁻¹^2*a*g*z 3*z 4 +
      2*b⁻¹^2*g*z 10*z 4 + 2*b⁻¹^2*g*z 4*z 6 + 4*b⁻¹*g⁻¹*d*u*z 1*z 5 - b⁻¹*g⁻¹*d*u*z 2*z 4 -
      2*b⁻¹*g⁻¹*d*u*z 5^2 - b⁻¹*g⁻¹*g*u*z 2^2/2 - b⁻¹*g⁻¹*s*u*z 4^2/2 + b⁻¹*g⁻¹*u*z 4^2/2 +
      2*b⁻¹*a*g*z 3*z 4 + 2*b⁻¹*a*z 3*z 4 + 2*b⁻¹*g*z 10*z 4 + 2*b⁻¹*g*z 4*z 6 - 4*b⁻¹*z 1*z 5
      + 2*b⁻¹*z 10*z 4 + b⁻¹*z 2*z 4 + 2*b⁻¹*z 4*z 6 + 2*b⁻¹*z 5^2 - g⁻¹^2*b^3*z 2^2/2 -
      g⁻¹^2*b^2*z 2^2 - g⁻¹^2*b*z 2^2/2 + 3*g⁻¹^2*b*z 4^2/2 + 2*g⁻¹*a*b*z 3*z 4 - g⁻¹*b^2*z
      2^2/2 - 4*g⁻¹*b*z 1*z 5 + 2*g⁻¹*b*z 10*z 4 - 3*g⁻¹*b*z 2^2/2 + g⁻¹*b*z 2*z 4 + 2*g⁻¹*b*z
      4*z 6 + 2*g⁻¹*b*z 5^2 - 4*g⁻¹*z 1*z 5 - g⁻¹*z 2^2 + g⁻¹*z 2*z 4 + 3*g⁻¹*z 4^2/2 +
      2*g⁻¹*z 5^2 + 4*a*z 3*z 4 - 4*z 1*z 5 + 4*z 10*z 4 + z 2*z 4 + 4*z 4*z 6 + 2*z 5^2) * (mul_inv_cancel₀ spec.s0) +
    (4*b⁻¹*b*z 14*z 2) * (mul_inv_cancel₀ sn) +
    (2*b⁻¹^2*g⁻¹*s⁻¹*a*d^3*u*z 3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*a*d*g*z 3*z 4 +
      2*b⁻¹^2*g⁻¹*s⁻¹*d^3*u*z 10*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*d^3*u*z 4*z 6 + 2*b⁻¹^2*g⁻¹*s⁻¹*d*g*z
      10*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*d*g*z 4*z 6 - 2*b⁻¹^2*g⁻¹*a*d*g*u*z 3*z 4 - 2*b⁻¹^2*g⁻¹*d*g*u*z
      10*z 4 - 2*b⁻¹^2*g⁻¹*d*g*u*z 4*z 6 - b⁻¹*g⁻¹^2*s⁻¹*d^2*u^3*z 2^2/2 +
      3*b⁻¹*g⁻¹^2*s⁻¹*d^2*u*z 4^2/2 - 2*b⁻¹*g⁻¹^2*a*b*d^2*u*z 1*z 8 - 2*b⁻¹*g⁻¹^2*b*d^2*u*z
      0*z 8 + b⁻¹*g⁻¹^2*b*d^2*u*z 2*z 6 - b⁻¹*g⁻¹^2*d^3*u*z 6^2/2 + b⁻¹*g⁻¹^2*d^2*u*z 2^2/2 -
      3*b⁻¹*g⁻¹^2*d^2*u*z 4^2/2 + 2*b⁻¹*g⁻¹*s⁻¹*a*d^3*z 3*z 4 + 2*b⁻¹*g⁻¹*s⁻¹*a*d^2*z 3*z 4 +
      2*b⁻¹*g⁻¹*s⁻¹*d^3*z 10*z 4 + 2*b⁻¹*g⁻¹*s⁻¹*d^3*z 4*z 6 - 4*b⁻¹*g⁻¹*s⁻¹*d^2*u*z 1*z 5 +
      b⁻¹*g⁻¹*s⁻¹*d^2*u*z 2*z 4 + 2*b⁻¹*g⁻¹*s⁻¹*d^2*u*z 5^2 + 2*b⁻¹*g⁻¹*s⁻¹*d^2*z 10*z 4 +
      2*b⁻¹*g⁻¹*s⁻¹*d^2*z 4*z 6 - 2*b⁻¹*g⁻¹*s⁻¹*d*z 4^2 + 2*b⁻¹*g⁻¹*a*d*g*z 3*z 6 +
      4*b⁻¹*g⁻¹*a*d*s*z 3*z 6 - 4*b⁻¹*g⁻¹*a*d*u*z 3*z 6 + 2*b⁻¹*g⁻¹*d*g*z 0*z 13 +
      2*b⁻¹*g⁻¹*d*g*z 10*z 6 - 2*b⁻¹*g⁻¹*d*g*z 13*z 8 + 2*b⁻¹*g⁻¹*d*g*z 6^2 + 6*b⁻¹*g⁻¹*d*s*z
      6^2 + 2*b⁻¹*g⁻¹*d*u*z 4^2 - 6*b⁻¹*g⁻¹*d*u*z 6^2 + 2*b⁻¹*s⁻¹*a*d*z 3*z 4 + 2*b⁻¹*s⁻¹*a*z
      3*z 4 + 2*b⁻¹*s⁻¹*d*z 10*z 4 + 2*b⁻¹*s⁻¹*d*z 4*z 6 + 2*b⁻¹*s⁻¹*z 10*z 4 + 2*b⁻¹*s⁻¹*z
      4*z 6 - 2*b⁻¹*a*d*z 3*z 4 - 2*b⁻¹*a*z 3*z 4 - 2*b⁻¹*d*z 10*z 4 - 2*b⁻¹*d*z 4*z 6 -
      2*b⁻¹*z 10*z 4 - 2*b⁻¹*z 4*z 6 - g⁻¹^2*s⁻¹*d^2*u^2*z 2^2/2 - g⁻¹^2*s⁻¹*d^2*u*z 2^2/2 -
      g⁻¹^2*s⁻¹*d^2*z 2^2/2 + 3*g⁻¹^2*s⁻¹*d^2*z 4^2/2 - g⁻¹^2*s⁻¹*d*z 2^2/2 + 3*g⁻¹^2*s⁻¹*d*z
      4^2/2 + g⁻¹^2*b*d*u*z 2^2/2 - g⁻¹^2*d^3*z 6^2/2 + g⁻¹^2*d^2*z 2^2/2 - 3*g⁻¹^2*d^2*z
      4^2/2 - g⁻¹^2*d^2*z 6^2/2 + g⁻¹^2*d*s^2*z 6^2/2 + 3*g⁻¹^2*d*u*z 4^2/2 - g⁻¹^2*d*u*z
      6^2/2 + g⁻¹^2*d*z 2^2/2 - 3*g⁻¹^2*d*z 4^2 + 2*g⁻¹*s⁻¹*a*d^2*z 3*z 4 + 2*g⁻¹*s⁻¹*a*d*z
      3*z 4 - 4*g⁻¹*s⁻¹*d^2*z 1*z 5 + 2*g⁻¹*s⁻¹*d^2*z 10*z 4 + g⁻¹*s⁻¹*d^2*z 2*z 4 +
      2*g⁻¹*s⁻¹*d^2*z 4*z 6 + 2*g⁻¹*s⁻¹*d^2*z 5^2 - 8*g⁻¹*s⁻¹*d*z 1*z 5 + 2*g⁻¹*s⁻¹*d*z 10*z 4
      + 2*g⁻¹*s⁻¹*d*z 2*z 4 + 2*g⁻¹*s⁻¹*d*z 4*z 6 + 4*g⁻¹*s⁻¹*d*z 5^2 - 4*g⁻¹*s⁻¹*z 1*z 5 -
      g⁻¹*s⁻¹*z 2^2/2 + g⁻¹*s⁻¹*z 2*z 4 + 2*g⁻¹*s⁻¹*z 5^2 + 2*g⁻¹*a*d*z 3*z 4 + 2*g⁻¹*a*d*z
      4*z 7 + 4*g⁻¹*d*z 1*z 5 + 4*g⁻¹*d*z 11*z 3 + 8*g⁻¹*d*z 11*z 7 - 2*g⁻¹*d*z 12*z 7 -
      g⁻¹*d*z 2*z 4 + 4*g⁻¹*d*z 3*z 7 + 3*g⁻¹*d*z 4^2/2 - 3*g⁻¹*d*z 4*z 6 - 2*g⁻¹*d*z 5^2 -
      g⁻¹*d*z 6^2/2 + 4*g⁻¹*d*z 7^2 + 4*g⁻¹*z 1*z 5 + g⁻¹*z 2^2/2 - g⁻¹*z 2*z 4 - 2*g⁻¹*z 5^2
      + 2*s⁻¹*a*d*z 3*z 4 + 2*s⁻¹*a*z 3*z 4 + 2*s⁻¹*d*z 10*z 4 + 2*s⁻¹*d*z 4*z 6 + 2*s⁻¹*z
      10*z 4 + s⁻¹*z 2^2/2 + 2*s⁻¹*z 4*z 6 - 2*a*z 3*z 4 - 2*z 10*z 4 + 4*z 14*z 2 - z 2^2/2 -
      2*z 4*z 6) * (mul_inv_cancel₀ un) +
    (2*b⁻¹^2*s⁻¹*a*d^2*z 3*z 4 + 2*b⁻¹^2*s⁻¹*a*d*z 3*z 4 + 2*b⁻¹^2*s⁻¹*d^2*z 10*z 4 +
      2*b⁻¹^2*s⁻¹*d^2*z 4*z 6 + 2*b⁻¹^2*s⁻¹*d*z 10*z 4 + 2*b⁻¹^2*s⁻¹*d*z 4*z 6 -
      2*b⁻¹^2*a*d*u*z 3*z 4 - 2*b⁻¹^2*d*u*z 10*z 4 - 2*b⁻¹^2*d*u*z 4*z 6 - b⁻¹*g⁻¹*s⁻¹*d*z
      2^2/2 + 3*b⁻¹*g⁻¹*s⁻¹*d*z 4^2/2 - b⁻¹*g⁻¹*d^2*z 6^2/2 + b⁻¹*g⁻¹*d*z 2^2/2 -
      3*b⁻¹*g⁻¹*d*z 4^2/2 + 2*b⁻¹*s⁻¹*a*d^2*z 3*z 4 + 2*b⁻¹*s⁻¹*a*d*z 3*z 4 + 2*b⁻¹*s⁻¹*d^2*z
      10*z 4 + 2*b⁻¹*s⁻¹*d^2*z 4*z 6 - 4*b⁻¹*s⁻¹*d*z 1*z 5 + 2*b⁻¹*s⁻¹*d*z 10*z 4 +
      b⁻¹*s⁻¹*d*z 2*z 4 + 2*b⁻¹*s⁻¹*d*z 4*z 6 + 2*b⁻¹*s⁻¹*d*z 5^2 + b⁻¹*s⁻¹*u*z 2^2/2 -
      4*b⁻¹*s⁻¹*z 1*z 5 - b⁻¹*s⁻¹*z 2^2/2 + b⁻¹*s⁻¹*z 2*z 4 + 2*b⁻¹*s⁻¹*z 5^2 + 2*b⁻¹*a*d*z
      3*z 6 + 2*b⁻¹*d*z 0*z 13 + 2*b⁻¹*d*z 10*z 6 - 2*b⁻¹*d*z 13*z 8 + 6*b⁻¹*d*z 6^2 -
      2*b⁻¹*s*z 0*z 13 - b⁻¹*u*z 2^2/2 + 2*b⁻¹*z 0*z 13 + 4*b⁻¹*z 1*z 5 + b⁻¹*z 2^2/2 - b⁻¹*z
      2*z 4 - 2*b⁻¹*z 5^2 - g⁻¹*s⁻¹*b^2*d*z 2^2/2 - g⁻¹*s⁻¹*b^2*z 2^2/2 - 3*g⁻¹*s⁻¹*b*d*z
      2^2/2 - g⁻¹*s⁻¹*b*z 2^2 - 3*g⁻¹*s⁻¹*d*z 2^2/2 + 3*g⁻¹*s⁻¹*d*z 4^2/2 - g⁻¹*s⁻¹*z 2^2/2 +
      3*g⁻¹*s⁻¹*z 4^2/2 + g⁻¹*b^2*z 2^2/2 + g⁻¹*b*z 2^2 + g⁻¹*d*z 2^2/2 - 3*g⁻¹*d*z 4^2/2 +
      g⁻¹*d*z 6^2/2 + g⁻¹*z 2^2/2 - 3*g⁻¹*z 4^2/2 + 2*s⁻¹*a*d*z 3*z 4 + 2*s⁻¹*a*z 3*z 4 -
      4*s⁻¹*d*z 1*z 5 + 2*s⁻¹*d*z 10*z 4 + s⁻¹*d*z 2*z 4 + 2*s⁻¹*d*z 4*z 6 + 2*s⁻¹*d*z 5^2 -
      4*s⁻¹*z 1*z 5 + 2*s⁻¹*z 10*z 4 - s⁻¹*z 2^2/2 + s⁻¹*z 2*z 4 + 2*s⁻¹*z 4*z 6 + 2*s⁻¹*z 5^2
      - 2*a*z 3*z 4 + 4*z 1*z 5 - 2*z 10*z 4 + z 2^2/2 - z 2*z 4 - 2*z 4*z 6 - 2*z 5^2) * (mul_inv_cancel₀ ne) +
    (-2*b⁻¹^2*s⁻¹*a*g*z 3*z 4 - 2*b⁻¹^2*s⁻¹*g*z 10*z 4 - 2*b⁻¹^2*s⁻¹*g*z 4*z 6 +
      b⁻¹*g⁻¹*s⁻¹*z 4^2/2 - 4*b⁻¹*g⁻¹*a*s*z 3*z 6 + 4*b⁻¹*g⁻¹*a*u*z 3*z 6 + 9*b⁻¹*g⁻¹*d*z
      6^2/2 - 3*b⁻¹*g⁻¹*s*z 6^2/2 - b⁻¹*g⁻¹*u*z 4^2/2 + 3*b⁻¹*g⁻¹*u*z 6^2/2 - 2*b⁻¹*s⁻¹*a*g*z
      3*z 4 - 2*b⁻¹*s⁻¹*a*z 3*z 4 - 2*b⁻¹*s⁻¹*g*z 10*z 4 - 2*b⁻¹*s⁻¹*g*z 4*z 6 + 4*b⁻¹*s⁻¹*z
      1*z 5 - 2*b⁻¹*s⁻¹*z 10*z 4 - b⁻¹*s⁻¹*z 2*z 4 - 2*b⁻¹*s⁻¹*z 4*z 6 - 2*b⁻¹*s⁻¹*z 5^2 -
      2*b⁻¹*z 0*z 13 + g⁻¹^2*s⁻¹*b^3*z 2^2/2 + g⁻¹^2*s⁻¹*b^2*z 2^2 + g⁻¹^2*s⁻¹*b*z 2^2/2 -
      3*g⁻¹^2*s⁻¹*b*z 4^2/2 + g⁻¹^2*d^2*z 6^2/2 + g⁻¹^2*d*s*z 6^2/2 + g⁻¹^2*d*z 6^2/2 -
      2*g⁻¹*s⁻¹*a*b*z 3*z 4 + g⁻¹*s⁻¹*b^2*z 2^2/2 + 4*g⁻¹*s⁻¹*b*z 1*z 5 - 2*g⁻¹*s⁻¹*b*z 10*z 4
      + 3*g⁻¹*s⁻¹*b*z 2^2/2 - g⁻¹*s⁻¹*b*z 2*z 4 - 2*g⁻¹*s⁻¹*b*z 4*z 6 - 2*g⁻¹*s⁻¹*b*z 5^2 +
      4*g⁻¹*s⁻¹*z 1*z 5 + g⁻¹*s⁻¹*z 2^2 - g⁻¹*s⁻¹*z 2*z 4 - 3*g⁻¹*s⁻¹*z 4^2/2 - 2*g⁻¹*s⁻¹*z
      5^2 + 4*g⁻¹*a*z 4*z 7 - 2*g⁻¹*z 10*z 4 - 2*g⁻¹*z 11*z 7 + 2*g⁻¹*z 12*z 7 + g⁻¹*z 4*z 6 +
      2*g⁻¹*z 7^2 - 4*s⁻¹*a*z 3*z 4 + 4*s⁻¹*z 1*z 5 - 4*s⁻¹*z 10*z 4 - s⁻¹*z 2*z 4 - 4*s⁻¹*z
      4*z 6 - 2*s⁻¹*z 5^2) * (eq3) +
    (2*b⁻¹^2*g⁻¹*s⁻¹*a*d^3*z 3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*d^3*z 10*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*d^3*z 4*z
      6 - 2*b⁻¹^2*a*d*z 3*z 4 - 2*b⁻¹^2*d*z 10*z 4 - 2*b⁻¹^2*d*z 4*z 6 -
      b⁻¹*g⁻¹^2*s⁻¹*d^2*u^2*z 2^2/2 - b⁻¹*g⁻¹^2*s⁻¹*d^2*u*z 2^2/2 - b⁻¹*g⁻¹^2*s⁻¹*d^2*z 2^2/2
      + 3*b⁻¹*g⁻¹^2*s⁻¹*d^2*z 4^2/2 - b⁻¹*g⁻¹^2*d^3*z 6^2/2 + b⁻¹*g⁻¹^2*d^2*z 2^2/2 -
      3*b⁻¹*g⁻¹^2*d^2*z 4^2/2 - 4*b⁻¹*g⁻¹*s⁻¹*d^2*z 1*z 5 + b⁻¹*g⁻¹*s⁻¹*d^2*z 2*z 4 +
      2*b⁻¹*g⁻¹*s⁻¹*d^2*z 5^2 - 4*b⁻¹*g⁻¹*s⁻¹*d*z 1*z 5 + b⁻¹*g⁻¹*s⁻¹*d*z 2*z 4 +
      2*b⁻¹*g⁻¹*s⁻¹*d*z 5^2 + 4*b⁻¹*g⁻¹*d*z 1*z 5 - b⁻¹*g⁻¹*d*z 2*z 4 + 3*b⁻¹*g⁻¹*d*z 4^2/2 -
      2*b⁻¹*g⁻¹*d*z 5^2 - 9*b⁻¹*g⁻¹*d*z 6^2/2 + b⁻¹*s⁻¹*z 2^2/2 - b⁻¹*z 2^2/2 -
      g⁻¹^2*s⁻¹*b*d^2*z 2^2/2 - g⁻¹^2*s⁻¹*d^2*u*z 2^2/2 - g⁻¹^2*s⁻¹*d^2*z 2^2 + g⁻¹^2*b*d*z
      2^2/2 + 3*g⁻¹^2*d*z 4^2/2 - g⁻¹^2*d*z 6^2/2) * (eq2) +
    (2*b⁻¹^2*g⁻¹*s⁻¹*a*d^2*z 3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*d^2*z 10*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*d^2*z 4*z
      6 + 2*b⁻¹^2*s⁻¹*a*d*z 3*z 4 + 2*b⁻¹^2*s⁻¹*a*z 3*z 4 + 2*b⁻¹^2*s⁻¹*d*z 10*z 4 +
      2*b⁻¹^2*s⁻¹*d*z 4*z 6 + 2*b⁻¹^2*s⁻¹*z 10*z 4 + 2*b⁻¹^2*s⁻¹*z 4*z 6 - 2*b⁻¹^2*a*z 3*z 4 -
      2*b⁻¹^2*z 10*z 4 - 2*b⁻¹^2*z 4*z 6 - b⁻¹*g⁻¹^2*s⁻¹*d*z 2^2/2 + 3*b⁻¹*g⁻¹^2*s⁻¹*d*z 4^2/2
      - b⁻¹*g⁻¹^2*d^2*z 6^2/2 + b⁻¹*g⁻¹^2*d*z 2^2/2 - 3*b⁻¹*g⁻¹^2*d*z 4^2/2 +
      2*b⁻¹*g⁻¹*s⁻¹*a*d^2*z 3*z 4 + 2*b⁻¹*g⁻¹*s⁻¹*a*d*z 3*z 4 + 2*b⁻¹*g⁻¹*s⁻¹*d^2*z 10*z 4 +
      2*b⁻¹*g⁻¹*s⁻¹*d^2*z 4*z 6 - 4*b⁻¹*g⁻¹*s⁻¹*d*z 1*z 5 + 2*b⁻¹*g⁻¹*s⁻¹*d*z 10*z 4 +
      b⁻¹*g⁻¹*s⁻¹*d*z 2*z 4 + 2*b⁻¹*g⁻¹*s⁻¹*d*z 4*z 6 + 2*b⁻¹*g⁻¹*s⁻¹*d*z 5^2 -
      4*b⁻¹*g⁻¹*s⁻¹*z 1*z 5 - b⁻¹*g⁻¹*s⁻¹*z 2^2/2 + b⁻¹*g⁻¹*s⁻¹*z 2*z 4 + 2*b⁻¹*g⁻¹*s⁻¹*z 5^2
      + 4*b⁻¹*g⁻¹*d*z 6^2 + 4*b⁻¹*g⁻¹*z 1*z 5 + b⁻¹*g⁻¹*z 2^2/2 - b⁻¹*g⁻¹*z 2*z 4 -
      2*b⁻¹*g⁻¹*z 5^2 + 2*b⁻¹*s⁻¹*a*d*z 3*z 4 + 2*b⁻¹*s⁻¹*a*z 3*z 4 + 2*b⁻¹*s⁻¹*d*z 10*z 4 +
      2*b⁻¹*s⁻¹*d*z 4*z 6 + 2*b⁻¹*s⁻¹*z 10*z 4 + 2*b⁻¹*s⁻¹*z 4*z 6 - 2*b⁻¹*a*z 3*z 4 - 2*b⁻¹*z
      10*z 4 - 2*b⁻¹*z 4*z 6 - g⁻¹^2*s⁻¹*b^2*d*z 2^2/2 - g⁻¹^2*s⁻¹*b^2*z 2^2/2 -
      3*g⁻¹^2*s⁻¹*b*d*z 2^2/2 - g⁻¹^2*s⁻¹*b*z 2^2 - 3*g⁻¹^2*s⁻¹*d*z 2^2/2 + 3*g⁻¹^2*s⁻¹*d*z
      4^2/2 - g⁻¹^2*s⁻¹*z 2^2/2 + 3*g⁻¹^2*s⁻¹*z 4^2/2 + g⁻¹^2*b^2*z 2^2/2 + g⁻¹^2*b*z 2^2 +
      g⁻¹^2*d*z 2^2/2 - 3*g⁻¹^2*d*z 4^2/2 + g⁻¹^2*d*z 6^2/2 + g⁻¹^2*z 2^2/2 - 3*g⁻¹^2*z 4^2/2
      + 2*g⁻¹*s⁻¹*a*d*z 3*z 4 + 2*g⁻¹*s⁻¹*a*z 3*z 4 - 4*g⁻¹*s⁻¹*d*z 1*z 5 + 2*g⁻¹*s⁻¹*d*z 10*z
      4 + g⁻¹*s⁻¹*d*z 2*z 4 + 2*g⁻¹*s⁻¹*d*z 4*z 6 + 2*g⁻¹*s⁻¹*d*z 5^2 - 4*g⁻¹*s⁻¹*z 1*z 5 +
      2*g⁻¹*s⁻¹*z 10*z 4 - g⁻¹*s⁻¹*z 2^2/2 + g⁻¹*s⁻¹*z 2*z 4 + 2*g⁻¹*s⁻¹*z 4*z 6 + 2*g⁻¹*s⁻¹*z
      5^2 - 2*g⁻¹*a*z 3*z 4 + 4*g⁻¹*z 1*z 5 - 2*g⁻¹*z 10*z 4 + g⁻¹*z 2^2/2 - g⁻¹*z 2*z 4 -
      2*g⁻¹*z 4*z 6 - 2*g⁻¹*z 5^2) * (eq1+eq2-eq3)

end
end Ericksen.AppendixJ.Minus
