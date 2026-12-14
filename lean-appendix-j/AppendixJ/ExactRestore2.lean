import AppendixJ.ExactPolar
import AppendixJ.ExactForce11
import AppendixJ.ExactForce12
import AppendixJ.ExactForce16
import AppendixJ.ExactForce25

/-! Recover the six quadratic velocities of the first free derivatives. -/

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

def E2_1 (a r : ℂ) (z : V) : ℂ :=
      (((((-2*a^(2:ℕ)-2)/(a)*z 0*z 8 +
      -z 1*z 13) +
      ((-a^(3:ℕ)-a)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (a^(2:ℕ)+1)/(2*a)*z 2*z 6)) +
      (((-2*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 12 +
      -2*a*z 3*z 3) +
      (-3*z 3*z 6 +
      (-2*a*z 3*z 7 +
      -4*z 3*z 10)))) +
      (((-z 3*z 14 +
      (-7*a^(3:ℕ))/(4*r)*z 4*z 4) +
      ((a)/(2)*z 4*z 6 +
      ((-a^(2:ℕ))/(r)*z 4*z 7 +
      (-a^(2:ℕ))/(r)*z 4*z 11))) +
      (((-a^(4:ℕ)-a^(2:ℕ)-r)/(4*a^(3:ℕ))*z 6*z 6 +
      -2*z 6*z 7) +
      (-z 6*z 11 +
      (-2*z 7*z 10 +
      (-a^(2:ℕ)-1)/(a)*z 8*z 8)))))

theorem readE2_1 (z : V) :
    quad a z (second (metric s u) bx qx tx 2 1) =
      E2_1 a r z := by
  simp [second,restore,zeroTail,readR11 c hr,smul_eq_mul,
    R11,E2_1]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E2_2 (a r : ℂ) (z : V) : ℂ :=
      (((((-r)/(a^(2:ℕ))*z 0*z 13 +
      (2*a^(2:ℕ)+2)*z 1*z 5) +
      ((-a^(2:ℕ)*r-r)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (-a^(2:ℕ)-1)/(2)*z 2*z 4)) +
      ((-2*a*z 3*z 4 +
      (-3*r)/(a)*z 3*z 6) +
      (-2*z 3*z 7 +
      (-2*z 3*z 11 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-r)/(4*r)*z 4*z 4)))) +
      ((((1)/(2)*z 4*z 6 +
      -a*z 4*z 7) +
      (-3*z 4*z 10 +
      (2*z 4*z 14 +
      (-a^(2:ℕ)-1)*z 5*z 5))) +
      (((-15*r)/(4*a^(2:ℕ))*z 6*z 6 +
      (-r)/(a^(2:ℕ))*z 6*z 10) +
      (-2*z 7*z 11 +
      (z 7*z 12 +
      (r)/(a^(2:ℕ))*z 8*z 13)))))

theorem readE2_2 (z : V) :
    quad a z (second (metric s u) bx qx tx 2 2) =
      E2_2 a r z := by
  simp [second,restore,zeroTail,readR16 c hr,smul_eq_mul,
    R16,E2_2]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E2_3 (a r : ℂ) (z : V) : ℂ :=
      (((((2*a^(2:ℕ)+2)/(a)*z 0*z 5 +
      ((a^(2:ℕ)+1)/(a^(2:ℕ))*z 0*z 8 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(2*a^(4:ℕ))*z 0*z 13)) +
      (((-2*a^(2:ℕ)-2)*z 1*z 5 +
      (a^(2:ℕ)+1)/(a)*z 1*z 8) +
      ((a^(2:ℕ)*r-a^(2:ℕ)+r-1)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (a^(2:ℕ)+1)/(a)*z 2*z 3))) +
      ((((a^(2:ℕ)+1)/(2)*z 2*z 4 +
      (a^(2:ℕ)+1)/(2*a^(2:ℕ))*z 2*z 6) +
      ((a^(2:ℕ)+1)/(a)*z 2*z 7 +
      (a^(2:ℕ)+1)/(a^(2:ℕ))*z 2*z 10)) +
      ((-2*z 3*z 3 +
      -4*a*z 3*z 4) +
      ((2*r)/(a)*z 3*z 6 +
      2*z 3*z 7)))) +
      ((((-2*z 3*z 11 +
      -5*z 3*z 12) +
      ((a^(4:ℕ)+a^(2:ℕ)*r+9*a^(2:ℕ)+r)/(4*r)*z 4*z 4 +
      -6*z 4*z 6)) +
      ((2*a*z 4*z 7 +
      -2*z 4*z 10) +
      (-2*z 4*z 14 +
      (a^(2:ℕ)+1)*z 5*z 5))) +
      ((((-a^(2:ℕ)-1)/(a)*z 5*z 8 +
      (-a^(4:ℕ)+15*a^(2:ℕ)*r-a^(2:ℕ)-r)/(4*a^(4:ℕ))*z 6*z 6) +
      ((-a^(4:ℕ)+a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(4:ℕ))*z 6*z 10 +
      2*z 7*z 11)) +
      ((-z 7*z 12 +
      (-a^(2:ℕ)-1)/(a^(2:ℕ))*z 8*z 8) +
      ((a^(2:ℕ)+1)/(a^(2:ℕ))*z 8*z 9 +
      (a^(4:ℕ)-a^(2:ℕ)*r+a^(2:ℕ)+r)/(2*a^(4:ℕ))*z 8*z 13)))))

theorem readE2_3 (z : V) :
    quad a z (second (metric s u) bx qx tx 2 3) =
      E2_3 a r z := by
  simp [second,restore,zeroTail,readR12 c hr,readR16 c hr,smul_eq_mul,
    R12,R16,E2_3]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E2_5 (a r : ℂ) (z : V) : ℂ :=
      (((((-a^(2:ℕ)-1)*z 0*z 5 +
      ((-2*a^(2:ℕ)-2)/(a)*z 0*z 8 +
      (-a^(3:ℕ)-a)*z 1*z 5)) +
      (((2*a^(2:ℕ)+2)*z 1*z 8 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 1*z 13) +
      ((a^(3:ℕ)*r-a^(3:ℕ)+a*r-a)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (a^(2:ℕ)+1)*z 2*z 3))) +
      ((((a^(3:ℕ)+a)/(2)*z 2*z 4 +
      (a^(2:ℕ)+1)/(2*a)*z 2*z 6) +
      ((a^(2:ℕ)+1)*z 2*z 7 +
      (a^(2:ℕ)+1)*z 2*z 11)) +
      (((-2*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 12 +
      -2*a*z 3*z 3) +
      ((-a^(4:ℕ)-a^(2:ℕ)*r-3*a^(2:ℕ)-r)/(a^(2:ℕ))*z 3*z 6 +
      -2*a*z 3*z 7)))) +
      (((-4*z 3*z 10 +
      (-z 3*z 14 +
      (a^(5:ℕ)+a^(3:ℕ)*r-7*a^(3:ℕ)+a*r)/(4*r)*z 4*z 4)) +
      ((6*a*z 4*z 6 +
      (a^(4:ℕ)+a^(2:ℕ)*r-a^(2:ℕ)+r)/(r)*z 4*z 7) +
      ((a^(4:ℕ)+a^(2:ℕ)*r-a^(2:ℕ)+r)/(r)*z 4*z 11 +
      (2*a^(2:ℕ)+2)*z 5*z 8))) +
      ((((-a^(2:ℕ)-1)*z 5*z 9 +
      (-a^(4:ℕ)-9*a^(2:ℕ)*r-a^(2:ℕ)-r)/(4*a^(3:ℕ))*z 6*z 6) +
      (4*z 6*z 7 +
      4*z 6*z 11)) +
      ((2*a*z 7*z 7 +
      2*z 7*z 10) +
      (-5*z 7*z 14 +
      (-a^(2:ℕ)-1)/(a)*z 8*z 8)))))

theorem readE2_5 (z : V) :
    quad a z (second (metric s u) bx qx tx 2 5) =
      E2_5 a r z := by
  simp [second,restore,zeroTail,readR11 c hr,readR25 c hr,smul_eq_mul,
    R11,R25,E2_5]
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
