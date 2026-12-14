import AppendixJ.ExactBrackets0
import AppendixJ.ExactBrackets1
import AppendixJ.ExactBrackets2

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

variable (c : Domain s u a) (hr : radius s a = r)
include c hr

def R2 (a r : ℂ) (z : V) : ℂ :=
      (((((-8*a^(2:ℕ)-8*r)/(a)*z 0*z 3 +
      (-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 0*z 6) +
      ((-4*a^(2:ℕ)-4*r)/(a)*z 0*z 7 +
      (-8*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 0*z 10)) +
      (((-4*a^(2:ℕ)-4*r)/(r)*z 1*z 3 +
      (-4*a^(2:ℕ)-4*r)/(a)*z 1*z 6) +
      ((-8*a^(2:ℕ)-8*r)/(r)*z 1*z 7 +
      ((-8*a^(2:ℕ)-8*r)/(r)*z 1*z 11 +
      (2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r^(2:ℕ)+2*r)/(r)*z 3*z 5)))) +
      ((((-4*a^(2:ℕ)-4*r)/(a)*z 3*z 8 +
      (2*a^(2:ℕ)+2*r)/(r)*z 4*z 9) +
      ((a^(4:ℕ)+2*a^(2:ℕ)*r+r^(2:ℕ))/(a^(2:ℕ)*r)*z 4*z 13 +
      ((-2*a^(2:ℕ)-2*r)/(a)*z 5*z 6 +
      (4*a^(2:ℕ)+4*r)/(r)*z 5*z 7))) +
      (((-2*a^(2:ℕ)-2*r)/(r)*z 5*z 11 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6*z 8) +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 9 +
      ((-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r^(2:ℕ)-2*r)/(a*r)*z 7*z 8 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 8*z 10)))))

theorem readR2 (z : V) :
    quad a z (forceAt (metric s u) bx qx 2) =
      R2 a r z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,var_mul,base_b,var_b,bracket_lin c.spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, Jet.diff x y 0 = 0 from by simp [Jet.diff],
    readY0_0 c hr,readY0_1 c hr,readY0_2 c hr,readY0_4 c hr,readY0_5 c hr,readY0_7 c hr,readY0_8 c hr,readY1_0 c hr,readY1_1 (r := r),readY1_2 c hr,readY1_3 c hr,readY1_5 c hr,readY1_6 c hr,readY1_8 c hr,readY2_2 c hr]
  simp [Y0_0,Y0_1,Y0_2,Y0_4,Y0_5,Y0_7,Y0_8,Y1_0,Y1_1,Y1_2,Y1_3,Y1_5,Y1_6,Y1_8,Y2_2,R2,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
