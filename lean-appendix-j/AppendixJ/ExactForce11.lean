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

def R11 (a r : ℂ) (z : V) : ℂ :=
      (((((-4*a^(4:ℕ)-4*a^(2:ℕ)*r-4*a^(2:ℕ)-4*r)/(a^(3:ℕ))*z 0*z 8 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 1*z 13) +
      ((-a^(2:ℕ)-1)/(2*a)*z 2*z 2 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(3:ℕ))*z 2*z 6)) +
      ((-4*z 2*z 12 +
      (-4*a^(2:ℕ)-4*r)/(a)*z 3*z 3) +
      ((-6*a^(2:ℕ)-6*r)/(a^(2:ℕ))*z 3*z 6 +
      ((-4*a^(2:ℕ)-4*r)/(a)*z 3*z 7 +
      (-8*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 3*z 10)))) +
      ((((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 3*z 14 +
      (-7*a^(3:ℕ)-7*a*r)/(2*r)*z 4*z 4) +
      ((a^(2:ℕ)+r)/(a)*z 4*z 6 +
      ((-2*a^(2:ℕ)-2*r)/(r)*z 4*z 7 +
      (-2*a^(2:ℕ)-2*r)/(r)*z 4*z 11))) +
      (((-a^(6:ℕ)-a^(4:ℕ)*r-a^(4:ℕ)-2*a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(5:ℕ))*z 6*z 6 +
      (-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 6*z 7) +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 11 +
      ((-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 7*z 10 +
      (-2*a^(4:ℕ)-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 8*z 8)))))

theorem readR11 (z : V) :
    quad a z (forceAt (metric s u) bx qx 11) =
      R11 a r z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,var_mul,base_b,var_b,bracket_lin c.spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, Jet.diff x y 0 = 0 from by simp [Jet.diff],
    readY0_2 c hr,readY0_3 c hr,readY0_7 c hr,readY1_2 c hr,readY2_0 (r := r),readY2_1 (r := r),readY2_2 c hr,readY2_3 c hr,readY2_5 (r := r),readY2_6 (r := r),readY2_8 (r := r)]
  simp [Y0_2,Y0_3,Y0_7,Y1_2,Y2_0,Y2_1,Y2_2,Y2_3,Y2_5,Y2_6,Y2_8,R11,smul_eq_mul,show metric s u 0 = s from rfl,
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
