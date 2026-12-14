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

def core5 (s u : ℂ) :=
  forceAt (metric s u) bx qx 22 + (2*(Pivot.scale s u-1)/Pivot.scale s u : ℂ) • forceAt (metric s u) bx qx 8

theorem reduce5 (r : ℂ) (R : Fin 27 → P) (t : Fin 2 → P) :
    lower r R t 8 = R 22 + (2*((-r)-1)/(-r) : ℂ) • R 8 := by
  dsimp [lower,lowerIndex,curlRows,pairAt,left,right,symbolCurl,labelIndex,
    finProdFinEquiv,labelSymbol,restore]
  rw [show -r-1 = -(r+1) by ring]
  simp only [div_neg]
  module

theorem as5 (s u : ℂ) : source s u 5 = core5 s u := by
  change lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 8 = _
  rw [reduce5,scale_eq]
  rfl

theorem gradeCore5 (s u : ℂ) : dilation (core5 s u) = (3:ℂ) • core5 s u := by
  simp only [core5,map_add,dsmul,grade_r,smul_add,smul_comm (3:ℂ)]

variable (spec : Angle.Simple s u)
include spec

theorem readCore5 (a : ℂ) (z : V) :
    quad a z (core5 s u) =
      (Pivot.scale s u-1) * qb (gap s u) (Pivot.scale s u) z := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp only [core5,map_add,map_smul]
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
    (b⁻¹*g*(2*b⁻¹^2*d⁻¹*a*b*d*z 2*z 3 + 2*b⁻¹^2*d⁻¹*b*d*z 10*z 2 + 2*b⁻¹^2*d⁻¹*b*d*z 2*z 6 -
      2*b⁻¹*d⁻¹*g⁻¹*a*b^2*g*z 1*z 8 - 2*b⁻¹*d⁻¹*g⁻¹*b^2*g*z 0*z 8 + b⁻¹*d⁻¹*g⁻¹*b^2*g*z 2*z 6
      - b⁻¹*d⁻¹*g⁻¹*b*d*g*z 6^2/2 + b⁻¹*d⁻¹*g⁻¹*b*g*z 2^2/2 - 3*b⁻¹*d⁻¹*g⁻¹*b*g*z 4^2/2 -
      b⁻¹*d⁻¹*b*z 2^2/2 - 2*b⁻¹*a*z 2*z 3 - 2*b⁻¹*z 10*z 2 - 2*b⁻¹*z 2*z 6 + 2*b⁻¹*z 2*(b +
      g)*(a*z 3 + z 10 + z 6) + d⁻¹*(-4*b⁻¹*a*g^2*z 2*z 3 - 4*b⁻¹*g^2*z 10*z 2 - 4*b⁻¹*g^2*z
      2*z 6 + 3*z 4^2)/2 - 4*a*z 2*z 3 - 4*z 10*z 2 - 4*z 2*z 6)) * (mul_inv_cancel₀ spec.s0) +
    (-2*b⁻¹^3*s⁻¹*a*b*g*u^2*z 2*z 3 - 2*b⁻¹^3*s⁻¹*b*g*u^2*z 10*z 2 - 2*b⁻¹^3*s⁻¹*b*g*u^2*z
      2*z 6 + 2*b⁻¹^3*a*b*g*z 2*z 3 + 2*b⁻¹^3*b*g*z 10*z 2 + 2*b⁻¹^3*b*g*z 2*z 6 -
      b⁻¹^2*g⁻¹*b*g^2*z 6^2/2 + 3*b⁻¹^2*s⁻¹*b*g*z 4^2/2 - 2*b⁻¹^2*a*b*g*z 3*z 6 -
      2*b⁻¹^2*b*g*z 0*z 13 - 2*b⁻¹^2*b*g*z 10*z 6 + b⁻¹^2*b*g*z 13*z 8 - 2*b⁻¹^2*b*g*z 6^2 -
      2*b⁻¹^2*g*z 2*(b + g)*(a*z 3 + z 10 + z 6) - 4*b⁻¹*g⁻¹*a*b*g*z 4*z 7 - 4*b⁻¹*g⁻¹*b*g*z
      11*z 7 - 4*b⁻¹*g⁻¹*b*g*z 7^2 - b⁻¹*s⁻¹*g*(-4*b⁻¹*a*g^2*z 2*z 3 - 4*b⁻¹*g^2*z 10*z 2 -
      4*b⁻¹*g^2*z 2*z 6 + 3*z 4^2)/2 + 4*b⁻¹*a*g*z 2*z 3 - 2*b⁻¹*a*g*z 6*z 7 + 4*b⁻¹*g*z 10*z
      2 - 2*b⁻¹*g*z 10*z 6 + 4*b⁻¹*g*z 2*z 6 + 5*b⁻¹*g*z 6^2/2 - 4*a*z 3*z 4 - 4*z 11*z 3 -
      4*z 3*z 7) * (mul_inv_cancel₀ sn) +
    (-2*b⁻¹^2*d⁻¹*s⁻¹*a*g^3*z 2*z 3 - 2*b⁻¹^2*d⁻¹*s⁻¹*g^3*z 10*z 2 - 2*b⁻¹^2*d⁻¹*s⁻¹*g^3*z
      2*z 6 - 2*b⁻¹^2*s⁻¹*a*g*u^2*z 2*z 3 - 2*b⁻¹^2*s⁻¹*g*u^2*z 10*z 2 - 2*b⁻¹^2*s⁻¹*g*u^2*z
      2*z 6 + 2*b⁻¹^2*a*g*z 2*z 3 + 2*b⁻¹^2*g*z 10*z 2 + 2*b⁻¹^2*g*z 2*z 6 -
      b⁻¹*d⁻¹*g⁻¹*s⁻¹*g^2*u^2*z 2^2/2 + 3*b⁻¹*d⁻¹*g⁻¹*s⁻¹*g^2*z 4^2/2 -
      2*b⁻¹*d⁻¹*g⁻¹*a*b*g^2*z 1*z 8 - 4*b⁻¹*d⁻¹*g⁻¹*a*b*g*s*z 3*z 4 + 4*b⁻¹*d⁻¹*g⁻¹*a*b*g*z
      3*z 4 - 2*b⁻¹*d⁻¹*g⁻¹*b*g^2*z 0*z 8 + b⁻¹*d⁻¹*g⁻¹*b*g^2*z 2*z 6 - 4*b⁻¹*d⁻¹*g⁻¹*b*g*s*z
      11*z 3 - 4*b⁻¹*d⁻¹*g⁻¹*b*g*s*z 3*z 7 + 4*b⁻¹*d⁻¹*g⁻¹*b*g*z 11*z 3 + 4*b⁻¹*d⁻¹*g⁻¹*b*g*z
      3*z 7 + b⁻¹*d⁻¹*g⁻¹*g^2*z 2^2/2 - 3*b⁻¹*d⁻¹*g⁻¹*g^2*z 4^2/2 + b⁻¹*d⁻¹*s⁻¹*g*u^2*z 2^2/2
      + 2*b⁻¹*d⁻¹*a*d*g*z 2*z 3 + 2*b⁻¹*d⁻¹*a*g^2*z 2*z 3 - 2*b⁻¹*d⁻¹*a*g*s*z 6*z 7 +
      2*b⁻¹*d⁻¹*a*g*z 6*z 7 + 2*b⁻¹*d⁻¹*d*g*z 10*z 2 + 2*b⁻¹*d⁻¹*d*g*z 2*z 6 + 2*b⁻¹*d⁻¹*g^2*z
      10*z 2 + 2*b⁻¹*d⁻¹*g^2*z 2*z 6 - 2*b⁻¹*d⁻¹*g*s*z 10*z 6 + 5*b⁻¹*d⁻¹*g*s*z 6^2/2 +
      2*b⁻¹*d⁻¹*g*z 10*z 6 - b⁻¹*d⁻¹*g*z 2^2/2 - 5*b⁻¹*d⁻¹*g*z 6^2/2 - b⁻¹*g⁻¹*g^2*z 6^2/2 -
      2*b⁻¹*s⁻¹*a*g^2*z 2*z 3 - 2*b⁻¹*s⁻¹*a*g*s*z 2*z 3 - 2*b⁻¹*s⁻¹*a*g*u*z 2*z 3 -
      2*b⁻¹*s⁻¹*g^2*z 10*z 2 - 2*b⁻¹*s⁻¹*g^2*z 2*z 6 - 2*b⁻¹*s⁻¹*g*s*z 10*z 2 -
      2*b⁻¹*s⁻¹*g*s*z 2*z 6 - 2*b⁻¹*s⁻¹*g*u*z 10*z 2 - 2*b⁻¹*s⁻¹*g*u*z 2*z 6 + 3*b⁻¹*s⁻¹*g*z
      4^2/2 - 2*b⁻¹*a*g*z 3*z 6 - 2*b⁻¹*g*z 0*z 13 - 2*b⁻¹*g*z 10*z 6 + b⁻¹*g*z 13*z 8 -
      2*b⁻¹*g*z 6^2 - 2*d⁻¹*g⁻¹*a*g^2*z 1*z 8 - 4*d⁻¹*g⁻¹*a*g*s*z 3*z 4 + 4*d⁻¹*g⁻¹*a*g*z 3*z
      4 - 2*d⁻¹*g⁻¹*g^2*z 0*z 8 + d⁻¹*g⁻¹*g^2*z 2*z 6 - 4*d⁻¹*g⁻¹*g*s*z 11*z 3 -
      4*d⁻¹*g⁻¹*g*s*z 3*z 7 + 4*d⁻¹*g⁻¹*g*z 11*z 3 + 4*d⁻¹*g⁻¹*g*z 3*z 7 + 2*d⁻¹*a*g*z 1*z 8 +
      2*d⁻¹*g*z 0*z 8 - d⁻¹*g*z 2*z 6 - 4*g⁻¹*a*g*z 4*z 7 + 4*g⁻¹*a*s*z 3*z 4 - 4*g⁻¹*a*u*z
      3*z 4 - 4*g⁻¹*g*z 10*z 4 + 4*g⁻¹*g*z 14*z 4 + 4*g⁻¹*s*z 11*z 3 + 4*g⁻¹*s*z 3*z 7 -
      4*g⁻¹*u*z 11*z 3 - 4*g⁻¹*u*z 3*z 7) * (mul_inv_cancel₀ un) +
    (-b⁻¹*d⁻¹*s⁻¹*g*u^2*z 2^2/2 + 3*b⁻¹*d⁻¹*s⁻¹*g*z 4^2/2 + b⁻¹*d⁻¹*g*z 2^2/2 - 3*b⁻¹*d⁻¹*g*z
      4^2/2 - b⁻¹*g*z 6^2/2 - 2*d⁻¹*a*g*z 1*z 8 - 4*d⁻¹*a*s*z 3*z 4 + 4*d⁻¹*a*z 3*z 4 -
      2*d⁻¹*g*z 0*z 8 + d⁻¹*g*z 2*z 6 - 4*d⁻¹*s*z 11*z 3 - 4*d⁻¹*s*z 3*z 7 + 4*d⁻¹*z 11*z 3 +
      4*d⁻¹*z 3*z 7 + 4*a*z 3*z 4 - 4*a*z 4*z 7 - 4*z 10*z 4 + 4*z 11*z 3 + 4*z 14*z 4 + 4*z
      3*z 7) * (mul_inv_cancel₀ ne) +
    (-2*b⁻¹^2*s⁻¹*a*g^2*z 2*z 3 + 2*b⁻¹^2*s⁻¹*a*g*z 2*z 3 - 2*b⁻¹^2*s⁻¹*g^2*z 10*z 2 -
      2*b⁻¹^2*s⁻¹*g^2*z 2*z 6 + 2*b⁻¹^2*s⁻¹*g*z 10*z 2 + 2*b⁻¹^2*s⁻¹*g*z 2*z 6 -
      b⁻¹*d⁻¹*s⁻¹*g*(-4*b⁻¹*a*g^2*z 2*z 3 - 4*b⁻¹*g^2*z 10*z 2 - 4*b⁻¹*g^2*z 2*z 6 + 3*z
      4^2)/2 - 2*b⁻¹*d⁻¹*a*g*z 6*z 7 - 2*b⁻¹*d⁻¹*g*z 10*z 6 + 5*b⁻¹*d⁻¹*g*z 6^2/2 +
      2*b⁻¹*s⁻¹*a*g*z 2*z 3 + 2*b⁻¹*s⁻¹*g*z 10*z 2 + 2*b⁻¹*s⁻¹*g*z 2*z 6 + 2*b⁻¹*a*z 6*z 7 +
      2*b⁻¹*z 10*z 6 + 2*b⁻¹*z 6^2 - 4*d⁻¹*a*z 3*z 4 - 4*d⁻¹*z 11*z 3 - 4*d⁻¹*z 3*z 7 +
      4*g⁻¹*a*z 3*z 4 + 4*g⁻¹*z 11*z 3 + 4*g⁻¹*z 3*z 7) * (eq3) +
    (-2*(b⁻¹^2*s⁻¹*a*g*u*z 2*z 3 + b⁻¹^2*s⁻¹*a*g*z 2*z 3 + b⁻¹^2*s⁻¹*g*u*z 10*z 2 +
      b⁻¹^2*s⁻¹*g*u*z 2*z 6 + b⁻¹^2*s⁻¹*g*z 10*z 2 + b⁻¹^2*s⁻¹*g*z 2*z 6 + b⁻¹*s⁻¹*a*g*z 2*z 3
      + b⁻¹*s⁻¹*g*z 10*z 2 + b⁻¹*s⁻¹*g*z 2*z 6 + b⁻¹*a*z 6*z 7 + b⁻¹*z 10*z 6 + b⁻¹*z 6^2 +
      2*g⁻¹*a*z 3*z 4 + 2*g⁻¹*z 11*z 3 + 2*g⁻¹*z 3*z 7)) * (eq2) +
    (2*(b⁻¹^2*d⁻¹*a*g^2*z 2*z 3 + b⁻¹^2*d⁻¹*g^2*z 10*z 2 + b⁻¹^2*d⁻¹*g^2*z 2*z 6 -
      b⁻¹^2*s⁻¹*a*g^2*z 2*z 3 + b⁻¹^2*s⁻¹*a*g*z 2*z 3 - b⁻¹^2*s⁻¹*g^2*z 10*z 2 -
      b⁻¹^2*s⁻¹*g^2*z 2*z 6 + b⁻¹^2*s⁻¹*g*z 10*z 2 + b⁻¹^2*s⁻¹*g*z 2*z 6 - b⁻¹*d⁻¹*a*g*z 2*z 3
      - b⁻¹*d⁻¹*g*z 10*z 2 - b⁻¹*d⁻¹*g*z 2*z 6 + b⁻¹*s⁻¹*a*g*z 2*z 3 + b⁻¹*s⁻¹*g*z 10*z 2 +
      b⁻¹*s⁻¹*g*z 2*z 6 + b⁻¹*a*z 6*z 7 + b⁻¹*z 10*z 6 + b⁻¹*z 6^2 + 2*g⁻¹*a*z 3*z 4 + 2*g⁻¹*z
      11*z 3 + 2*g⁻¹*z 3*z 7)) * (eq1+eq2-eq3)

end
end Ericksen.AppendixJ.Minus
