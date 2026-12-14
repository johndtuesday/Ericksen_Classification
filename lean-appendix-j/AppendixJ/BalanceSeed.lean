import AppendixJ.QuadPass

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
open MvPolynomial Jet Section Pivot Normal Quadratic
set_option synthInstance.maxHeartbeats 300000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

variable {s u : ℂ}

def scaledB (_a m h : ℂ) (z : V) := h*qb m h z

/-- The lower equation whose derivative is row 35. -/
def seed (s u : ℂ) : P :=
  forceAt (metric s u) bx qx 20 +
    (2*Pivot.scale s u/(Pivot.scale s u-1) : ℂ) • forceAt (metric s u) bx qx 16

theorem grade_seed (s u : ℂ) : dilation (seed s u) = (3:ℂ) • seed s u := by
  simp only [seed,map_add,dsmul,grade_r,smul_add,smul_comm (3:ℂ)]

theorem axial_seed (s u : ℂ) :
    condition s u 28 = spatial (metric s u) 2 (seed s u) := by
  simp [condition,Jet.residual,scale_eq,as_derivative,seed,dsmul]

theorem seed_square (spec : Angle.Simple s u) (a : ℂ) (z : V) :
    quad a z (seed s u) = scaledB a (gap s u) (Pivot.scale s u) z := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp only [seed,map_add,map_smul]
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,quad_y,var_mul,base_b,var_b,bracket_lin spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff]]
  simp only [show Pivot.scale s u-1 = (s-u)/(u-1) by unfold Pivot.scale; field_simp]
  simp [labelPart,labelIndex,finProdFinEquiv,
    scaledB,qb,gap,Pivot.scale,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl]
  simp only [show 1-u = -(u-1) by ring,neg_inv,div_eq_mul_inv,mul_inv_rev,inv_inv]
  generalize eg : s - u = g at ne ⊢
  generalize eb : u - 1 = b at un ⊢
  generalize ed : s - 1 = d at sn ⊢
  ring_nf
  -- Collect the coefficients of each displacement product separately.
  -- The four inverse identities remove denominators. The remaining
  -- terms are multiples of the three defining gap equations.
  linear_combination
    (2*b⁻¹^2*g⁻¹*s⁻¹*a*d^3*u*z 3*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*a*d*g*s*u*z 3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*a*d*g*z
      3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*d^3*u*z 10*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*d^3*u*z 4*z 6 -
      2*b⁻¹^2*g⁻¹*s⁻¹*d*g*s*u*z 10*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*d*g*s*u*z 4*z 6 + 2*b⁻¹^2*g⁻¹*s⁻¹*d*g*z
      10*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*d*g*z 4*z 6 - 2*b⁻¹*g⁻¹^2*s⁻¹*a*b*d^2*s*u*z 1*z 8 -
      2*b⁻¹*g⁻¹^2*s⁻¹*b*d^2*s*u*z 0*z 8 + b⁻¹*g⁻¹^2*s⁻¹*b*d^2*s*u*z 2*z 6 - b⁻¹*g⁻¹^2*s⁻¹*d^3*s*u*z
      6^2/2 + b⁻¹*g⁻¹^2*s⁻¹*d^2*s*u*z 2^2/2 - 3*b⁻¹*g⁻¹^2*s⁻¹*d^2*s*u*z 4^2/2 -
      b⁻¹*g⁻¹^2*s⁻¹*d^2*u^3*z 2^2/2 + 3*b⁻¹*g⁻¹^2*s⁻¹*d^2*u*z 4^2/2 - 4*b⁻¹*g⁻¹*s⁻¹*d^2*u*z 1*z 5 +
      b⁻¹*g⁻¹*s⁻¹*d^2*u*z 2*z 4 + 2*b⁻¹*g⁻¹*s⁻¹*d^2*u*z 5^2 + 2*b⁻¹*g⁻¹*s⁻¹*d*s*u*z 4^2 -
      2*b⁻¹*g⁻¹*s⁻¹*d*z 4^2 + 2*b⁻¹*g⁻¹*a*b*d*z 3*z 4 + 2*b⁻¹*g⁻¹*a*d*g*z 3*z 6 + 4*b⁻¹*g⁻¹*a*d*s*z
      3*z 6 - 4*b⁻¹*g⁻¹*a*d*u*z 3*z 6 + 3*b⁻¹*g⁻¹*b*d*z 4*z 6 + 2*b⁻¹*g⁻¹*b*s*z 10*z 4 -
      b⁻¹*g⁻¹*b*s*z 4*z 6 - 2*b⁻¹*g⁻¹*b*z 10*z 4 + b⁻¹*g⁻¹*b*z 4*z 6 + 2*b⁻¹*g⁻¹*d*g*z 0*z 13 +
      2*b⁻¹*g⁻¹*d*g*z 10*z 6 - 2*b⁻¹*g⁻¹*d*g*z 13*z 8 + 2*b⁻¹*g⁻¹*d*g*z 6^2 + 6*b⁻¹*g⁻¹*d*s*z 6^2 -
      6*b⁻¹*g⁻¹*d*u*z 6^2 + 4*d⁻¹*d*z 14*z 2 - 2*g⁻¹^2*s⁻¹*a*d^2*s*u*z 1*z 8 - 2*g⁻¹^2*s⁻¹*d^2*s*u*z
      0*z 8 + g⁻¹^2*s⁻¹*d^2*s*u*z 2*z 6 + 2*g⁻¹^2*a*d^2*u*z 1*z 8 + 2*g⁻¹^2*d^2*u*z 0*z 8 -
      g⁻¹^2*d^2*u*z 2*z 6 + 4*g⁻¹*a*d*z 3*z 4 + 2*g⁻¹*a*d*z 4*z 7 + 4*g⁻¹*d*z 11*z 3 + 8*g⁻¹*d*z
      11*z 7 - 2*g⁻¹*d*z 12*z 7 + 4*g⁻¹*d*z 3*z 7 + 4*g⁻¹*d*z 7^2 + 2*g⁻¹*s*z 10*z 4 - g⁻¹*s*z 4*z 6
      - 2*g⁻¹*z 10*z 4 + g⁻¹*z 4*z 6) * (mul_inv_cancel₀ un) +
    (2*b⁻¹^2*g⁻¹*a*b^2*d*z 3*z 4 - 2*b⁻¹^2*g⁻¹*a*d*g*u*z 3*z 4 + 3*b⁻¹^2*g⁻¹*b^2*d*z 4*z 6 +
      2*b⁻¹^2*g⁻¹*b^2*s*z 10*z 4 - b⁻¹^2*g⁻¹*b^2*s*z 4*z 6 - 2*b⁻¹^2*g⁻¹*b^2*z 10*z 4 +
      b⁻¹^2*g⁻¹*b^2*z 4*z 6 - 2*b⁻¹^2*g⁻¹*d*g*u*z 10*z 4 - 2*b⁻¹^2*g⁻¹*d*g*u*z 4*z 6 +
      2*b⁻¹^2*a*d*u*z 3*z 4 + 2*b⁻¹^2*d*u*z 10*z 4 + 2*b⁻¹^2*d*u*z 4*z 6 - b⁻¹*g⁻¹^2*b^2*d*u*z 2^2/2
      - 3*b⁻¹*g⁻¹^2*b*d*u*z 4^2/2 + 3*b⁻¹*g⁻¹^2*b*d*z 4^2/2 - b⁻¹*g⁻¹^2*d^3*u*z 6^2/2 -
      b⁻¹*g⁻¹*g*u*z 2^2/2 + b⁻¹*u*z 2^2/2 - 2*g⁻¹^2*a*d^2*u*z 1*z 8 - 2*g⁻¹^2*d^2*u*z 0*z 8 +
      g⁻¹^2*d^2*u*z 2*z 6) * (mul_inv_cancel₀ spec.s0) +
    (2*b⁻¹^2*s⁻¹*a*d*s*u*z 3*z 4 + 2*b⁻¹^2*s⁻¹*d*s*u*z 10*z 4 + 2*b⁻¹^2*s⁻¹*d*s*u*z 4*z 6 -
      2*b⁻¹^2*a*d*u*z 3*z 4 - 2*b⁻¹^2*d*u*z 10*z 4 - 2*b⁻¹^2*d*u*z 4*z 6 - 2*b⁻¹*g⁻¹*s⁻¹*d*s*u*z 4^2
      + 2*b⁻¹*g⁻¹*s⁻¹*d*z 4^2 + b⁻¹*g⁻¹*s⁻¹*g*s*u*z 2^2/2 - b⁻¹*g⁻¹*s⁻¹*g*u*z 2^2/2 +
      b⁻¹*g⁻¹*s⁻¹*s^2*u*z 4^2/2 - b⁻¹*g⁻¹*s⁻¹*s*u*z 4^2/2 - b⁻¹*g⁻¹*s⁻¹*s*z 4^2/2 + b⁻¹*g⁻¹*s⁻¹*z
      4^2/2 + 4*b⁻¹*g⁻¹*d*g*z 6^2 - 6*b⁻¹*g⁻¹*d*s*z 6^2 + 6*b⁻¹*g⁻¹*d*u*z 6^2 + 3*b⁻¹*g⁻¹*s^2*z
      6^2/2 - 3*b⁻¹*g⁻¹*s*u*z 6^2/2 - 3*b⁻¹*g⁻¹*s*z 6^2/2 + 3*b⁻¹*g⁻¹*u*z 6^2/2 + b⁻¹*s⁻¹*s*u*z
      2^2/2 + 2*b⁻¹*a*d*z 3*z 6 + 2*b⁻¹*d*z 0*z 13 + 2*b⁻¹*d*z 10*z 6 - 2*b⁻¹*d*z 13*z 8 + 6*b⁻¹*d*z
      6^2 - 2*b⁻¹*s*z 0*z 13 - b⁻¹*u*z 2^2/2 + 2*b⁻¹*z 0*z 13) * (mul_inv_cancel₀ ne) +
    (4*z 14*z 2) * (mul_inv_cancel₀ sn) +
    (2*b⁻¹^2*g⁻¹*s⁻¹*a*b^2*s*z 3*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*a*d^2*u*z 3*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*a*d*s*u*z
      3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*a*d*u*z 3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*a*g*s*u*z 3*z 4 -
      2*b⁻¹^2*g⁻¹*s⁻¹*a*g*z 3*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*a*s^2*u*z 3*z 4 + 4*b⁻¹^2*g⁻¹*s⁻¹*a*s*u*z 3*z 4
      - 2*b⁻¹^2*g⁻¹*s⁻¹*a*u*z 3*z 4 + 3*b⁻¹^2*g⁻¹*s⁻¹*b^2*s*z 4*z 6 - 2*b⁻¹^2*g⁻¹*s⁻¹*d^2*u*z 10*z 4
      - 2*b⁻¹^2*g⁻¹*s⁻¹*d^2*u*z 4*z 6 - 2*b⁻¹^2*g⁻¹*s⁻¹*d*s*u*z 10*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*d*s*u*z 4*z
      6 + 2*b⁻¹^2*g⁻¹*s⁻¹*d*u*z 10*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*d*u*z 4*z 6 + 2*b⁻¹^2*g⁻¹*s⁻¹*g*s*u*z 10*z
      4 + 2*b⁻¹^2*g⁻¹*s⁻¹*g*s*u*z 4*z 6 - 2*b⁻¹^2*g⁻¹*s⁻¹*g*z 10*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*g*z 4*z 6 -
      2*b⁻¹^2*g⁻¹*s⁻¹*s^2*u*z 10*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*s^2*u*z 4*z 6 + 4*b⁻¹^2*g⁻¹*s⁻¹*s*u*z 10*z 4
      + 4*b⁻¹^2*g⁻¹*s⁻¹*s*u*z 4*z 6 - 2*b⁻¹^2*g⁻¹*s⁻¹*u*z 10*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*u*z 4*z 6 -
      b⁻¹*g⁻¹^2*s⁻¹*b^2*s*u*z 2^2/2 - 3*b⁻¹*g⁻¹^2*s⁻¹*b*s*u*z 4^2/2 + 3*b⁻¹*g⁻¹^2*s⁻¹*b*s*z 4^2/2 -
      b⁻¹*g⁻¹^2*s⁻¹*d*s*u*z 2^2/2 + 3*b⁻¹*g⁻¹^2*s⁻¹*d*s*u*z 4^2/2 + b⁻¹*g⁻¹^2*s⁻¹*d*u^3*z 2^2/2 -
      3*b⁻¹*g⁻¹^2*s⁻¹*d*u*z 4^2/2 - 2*b⁻¹*g⁻¹^2*s⁻¹*g*s*u*z 4^2 + 2*b⁻¹*g⁻¹^2*s⁻¹*g*z 4^2 -
      b⁻¹*g⁻¹^2*s⁻¹*s^2*u*z 2^2/2 + 3*b⁻¹*g⁻¹^2*s⁻¹*s^2*u*z 4^2/2 + b⁻¹*g⁻¹^2*s⁻¹*s*u^3*z 2^2/2 +
      b⁻¹*g⁻¹^2*s⁻¹*s*u*z 2^2/2 - 3*b⁻¹*g⁻¹^2*s⁻¹*s*u*z 4^2 - b⁻¹*g⁻¹^2*s⁻¹*u^3*z 2^2/2 +
      3*b⁻¹*g⁻¹^2*s⁻¹*u*z 4^2/2 - b⁻¹*g⁻¹^2*b*s^2*z 6^2/2 + b⁻¹*g⁻¹^2*b*u*z 6^2/2 +
      b⁻¹*g⁻¹^2*d^2*u*z 6^2/2 + b⁻¹*g⁻¹^2*d*s*u*z 6^2/2 - b⁻¹*g⁻¹^2*d*u*z 6^2/2 + 4*b⁻¹*g⁻¹^2*g^2*z
      6^2 - 6*b⁻¹*g⁻¹^2*g*s*z 6^2 + 6*b⁻¹*g⁻¹^2*g*u*z 6^2 + b⁻¹*g⁻¹^2*s^2*u*z 6^2/2 -
      b⁻¹*g⁻¹^2*s*u*z 6^2 + b⁻¹*g⁻¹^2*u*z 6^2/2 + 4*b⁻¹*g⁻¹*s⁻¹*d*u*z 1*z 5 - b⁻¹*g⁻¹*s⁻¹*d*u*z 2*z
      4 - 2*b⁻¹*g⁻¹*s⁻¹*d*u*z 5^2 - 4*b⁻¹*g⁻¹*a*s*z 3*z 6 + 4*b⁻¹*g⁻¹*a*u*z 3*z 6 - 2*b⁻¹*z 0*z 13 +
      4*g⁻¹*a*z 4*z 7 - 2*g⁻¹*z 11*z 7 + 2*g⁻¹*z 12*z 7 + 2*g⁻¹*z 7^2) * (ed) +
    (2*b⁻¹^2*g⁻¹*s⁻¹*a*s^2*u*z 3*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*a*s*u*z 3*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*a*s*z 3*z 4
      + 2*b⁻¹^2*g⁻¹*s⁻¹*a*z 3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*s^2*u*z 10*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*s^2*u*z 4*z 6 -
      2*b⁻¹^2*g⁻¹*s⁻¹*s*u*z 10*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*s*u*z 4*z 6 - 2*b⁻¹^2*g⁻¹*s⁻¹*s*z 10*z 4 -
      2*b⁻¹^2*g⁻¹*s⁻¹*s*z 4*z 6 + 2*b⁻¹^2*g⁻¹*s⁻¹*z 10*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*z 4*z 6 +
      b⁻¹*g⁻¹^2*s⁻¹*g*s*u*z 2^2/2 - b⁻¹*g⁻¹^2*s⁻¹*g*u*z 2^2/2 + b⁻¹*g⁻¹^2*s⁻¹*s^2*u*z 2^2/2 -
      3*b⁻¹*g⁻¹^2*s⁻¹*s^2*u*z 4^2/2 - b⁻¹*g⁻¹^2*s⁻¹*s*u^2*z 2^2/2 - b⁻¹*g⁻¹^2*s⁻¹*s*u*z 2^2/2 +
      3*b⁻¹*g⁻¹^2*s⁻¹*s*u*z 4^2/2 + 3*b⁻¹*g⁻¹^2*s⁻¹*s*z 4^2/2 + b⁻¹*g⁻¹^2*s⁻¹*u^2*z 2^2/2 -
      3*b⁻¹*g⁻¹^2*s⁻¹*z 4^2/2 + 4*b⁻¹*g⁻¹^2*g*s*z 6^2 - 4*b⁻¹*g⁻¹^2*g*z 6^2 - b⁻¹*g⁻¹^2*s^2*z 6^2/2
      + b⁻¹*g⁻¹^2*s*u*z 6^2/2 + b⁻¹*g⁻¹^2*s*z 6^2/2 - b⁻¹*g⁻¹^2*u*z 6^2/2) * (eg) +
    (2*b⁻¹^2*g⁻¹*s⁻¹*a*b*s^2*z 3*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*a*b*s*z 3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*a*s^2*u*z
      3*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*a*s^2*z 3*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*a*s*u*z 3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*a*s*z
      3*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*b*s^2*z 10*z 4 + 2*b⁻¹^2*g⁻¹*s⁻¹*b*s^2*z 4*z 6 - 2*b⁻¹^2*g⁻¹*s⁻¹*b*s*z
      10*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*b*s*z 4*z 6 + 2*b⁻¹^2*g⁻¹*s⁻¹*s^2*u*z 10*z 4 +
      2*b⁻¹^2*g⁻¹*s⁻¹*s^2*u*z 4*z 6 - 2*b⁻¹^2*g⁻¹*s⁻¹*s^2*z 10*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*s^2*z 4*z 6 -
      2*b⁻¹^2*g⁻¹*s⁻¹*s*u*z 10*z 4 - 2*b⁻¹^2*g⁻¹*s⁻¹*s*u*z 4*z 6 + 2*b⁻¹^2*g⁻¹*s⁻¹*s*z 10*z 4 +
      2*b⁻¹^2*g⁻¹*s⁻¹*s*z 4*z 6 - b⁻¹*g⁻¹^2*s⁻¹*b*s^2*u*z 2^2/2 + b⁻¹*g⁻¹^2*s⁻¹*b*s*u*z 2^2/2 -
      b⁻¹*g⁻¹^2*s⁻¹*s^2*u^2*z 2^2/2 + b⁻¹*g⁻¹^2*s⁻¹*s^2*u*z 2^2/2 - 3*b⁻¹*g⁻¹^2*s⁻¹*s^2*u*z 4^2/2 +
      3*b⁻¹*g⁻¹^2*s⁻¹*s^2*z 4^2/2 + b⁻¹*g⁻¹^2*s⁻¹*s*u^2*z 2^2/2 - b⁻¹*g⁻¹^2*s⁻¹*s*u*z 2^2/2 +
      3*b⁻¹*g⁻¹^2*s⁻¹*s*u*z 4^2/2 - 3*b⁻¹*g⁻¹^2*s⁻¹*s*z 4^2/2 - b⁻¹*g⁻¹^2*s^3*z 6^2/2 +
      b⁻¹*g⁻¹^2*s^2*z 6^2/2 + b⁻¹*g⁻¹^2*s*u*z 6^2/2 - b⁻¹*g⁻¹^2*u*z 6^2/2) * (eb)

theorem lower (spec : Angle.Simple s u) (a : ℂ) :
    Starts a (seed s u) (scaledB a (gap s u) (Pivot.scale s u)) := by
  have f := Normal.forcing spec a
  refine ⟨?_,fun z => ?_,seed_square spec a⟩
  · simp [seed,force_base f,forceBase]
  · have sn := sub_ne_zero.mpr spec.s1
    have un := sub_ne_zero.mpr spec.u1
    have su := sub_ne_zero.mpr spec.su
    simp only [seed,map_add,map_smul,f z 20,f z 16]
    rw [show Pivot.scale s u-1 = (s-u)/(u-1) by unfold Pivot.scale; field_simp]
    simp [forceLin,Pivot.scale]
    field_simp (config := {maxDischargeDepth := 40}) [spec.s0]
    ring

theorem at35 (spec : Angle.Simple s u) (a : ℂ) : Starts a (condition s u 28)
    (next s u a 2 3 (scaledB a (gap s u) (Pivot.scale s u))) := by
  rw [axial_seed]
  exact propagate spec (grade_seed _ _) (lower spec a) 2

end
end Ericksen.AppendixJ.Balance
