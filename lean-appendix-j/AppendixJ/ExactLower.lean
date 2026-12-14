import AppendixJ.ExactPolar
import AppendixJ.ExactForce6
import AppendixJ.ExactForce2
import AppendixJ.ExactForce4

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

def A0 (a r : ℂ) (z : V) : ℂ :=
      (((-8*a*z 0*z 3 +
      (-8*z 0*z 6 +
      -4*z 0*z 10)) +
      (-8*a*z 1*z 6 +
      ((-8*a^(2:ℕ))/(r)*z 1*z 7 +
      (-4*a^(2:ℕ))/(r)*z 1*z 11))) +
      ((-4*a*z 3*z 8 +
      ((4*a^(2:ℕ))/(r)*z 4*z 9 +
      -4*a*z 5*z 6)) +
      (((4*a^(2:ℕ))/(r)*z 5*z 7 +
      4*z 6*z 8) +
      (-4*z 6*z 9 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 13))))

theorem readA0 (z : V) :
    quad a z (source s u 0) =
      A0 a r z := by
  change quad a z (lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 0) = _
  simp [lower,lowerIndex,curlRows,pairAt,symbolCurl,left,right,labelIndex,finProdFinEquiv,
    labelSymbol,restore,smul_eq_mul,readR6 c hr,readR2 c hr,readR4 c hr,R6,R2,R4,A0]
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
