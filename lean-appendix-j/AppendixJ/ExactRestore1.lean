import AppendixJ.ExactPolar
import AppendixJ.ExactForce0
import AppendixJ.ExactForce3
import AppendixJ.ExactForce4
import AppendixJ.ExactForce7
import AppendixJ.ExactForce8
import AppendixJ.ExactForce9
import AppendixJ.ExactForce17
import AppendixJ.ExactForce26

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

def E1_0 (a r : ℂ) (z : V) : ℂ :=
      (((((-3*z 0*z 0 +
      -6*a*z 0*z 1) +
      (-4*a*z 0*z 5 +
      4*z 0*z 8)) +
      ((-5*z 0*z 9 +
      (-a^(2:ℕ)-r)/(a^(2:ℕ))*z 0*z 13) +
      (-2*a^(2:ℕ)*z 1*z 5 +
      4*a*z 1*z 8))) +
      ((((a^(2:ℕ)*r+8*a^(2:ℕ))/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      -2*a*z 2*z 3) +
      ((a^(2:ℕ))/(2)*z 2*z 4 +
      -4*z 2*z 6)) +
      ((-4*z 2*z 10 +
      2*z 2*z 14) +
      ((a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 3 +
      (2*a^(3:ℕ))/(a^(2:ℕ)+1)*z 3*z 4)))) +
      (((((-a*r)/(a^(2:ℕ)+1)*z 3*z 6 +
      (2*a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 7) +
      ((a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 11 +
      (a^(6:ℕ)+a^(4:ℕ)*r+a^(2:ℕ)*r)/(4*r*(a^(2:ℕ)+1))*z 4*z 4)) +
      (((3*a^(2:ℕ))/(2*(a^(2:ℕ)+1))*z 4*z 6 +
      (2*a^(5:ℕ)+a^(3:ℕ)*r+2*a^(3:ℕ)+2*a*r)/(r*(a^(2:ℕ)+1))*z 4*z 7) +
      ((a^(2:ℕ))/(a^(2:ℕ)+1)*z 4*z 10 +
      a^(2:ℕ)*z 5*z 5))) +
      (((-4*a*z 5*z 8 +
      (4*a^(4:ℕ)-a^(2:ℕ)*r+4*a^(2:ℕ)+4*r)/(4*a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 6) +
      ((2*a^(4:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 10 +
      (2*a^(2:ℕ)+2*r)/(r)*z 7*z 7)) +
      (((2*a^(4:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(r*(a^(2:ℕ)+1))*z 7*z 11 +
      (-a^(2:ℕ))/(a^(2:ℕ)+1)*z 7*z 12) +
      (2*z 8*z 8 +
      (z 8*z 9 +
      (-a^(2:ℕ)-r)/(a^(2:ℕ))*z 8*z 13))))))

theorem readE1_0 (z : V) :
    quad a z (second (metric s u) bx qx tx 1 0) =
      E1_0 a r z := by
  simp [second,restore,zeroTail,readR0 c hr,readR8 c hr,smul_eq_mul,
    R0,R8,E1_0]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E1_1 (a r : ℂ) (z : V) : ℂ :=
      ((((-4*a*z 0*z 3 +
      -2*z 0*z 6) +
      (-2*a*z 0*z 7 +
      -4*z 0*z 10)) +
      ((-2*a*z 1*z 6 +
      (-4*a^(2:ℕ))/(r)*z 1*z 7) +
      ((-2*a^(2:ℕ))/(r)*z 1*z 11 +
      (1)/(2)*z 2*z 13))) +
      (((a^(2:ℕ)*z 3*z 5 +
      -2*a*z 3*z 8) +
      ((2*a^(2:ℕ))/(r)*z 4*z 9 +
      -a*z 5*z 6)) +
      (((2*a^(2:ℕ))/(r)*z 5*z 7 +
      z 6*z 8) +
      (-z 6*z 9 +
      (-a*z 7*z 8 +
      z 8*z 10)))))

theorem readE1_1 (z : V) :
    quad a z (second (metric s u) bx qx tx 1 1) =
      E1_1 a r z := by
  simp [second,restore,zeroTail,readR4 c hr,smul_eq_mul,
    R4,E1_1]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E1_2 (_a _r : ℂ) (z : V) : ℂ :=
      (2*z 1*z 6 +
      (z 7*z 9 +
      z 8*z 11))

theorem readE1_2 (z : V) :
    quad a z (second (metric s u) bx qx tx 1 2) =
      E1_2 a r z := by
  simp [second,restore,zeroTail,readR7 c hr,readR9 c hr,readR17 c hr,smul_eq_mul,
    R7,R9,R17,E1_2]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E1_3 (a r : ℂ) (z : V) : ℂ :=
      (((-z 1*z 14 +
      (-a^(2:ℕ)-1)/(a)*z 2*z 8) +
      ((a^(2:ℕ)+r)/(a^(2:ℕ))*z 3*z 13 +
      z 5*z 14)) +
      (((a^(4:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)+r)/(a^(3:ℕ))*z 6*z 8 +
      -z 7*z 8) +
      ((a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 7*z 13 +
      (-z 8*z 11 +
      2*z 8*z 12))))

theorem readE1_3 (z : V) :
    quad a z (second (metric s u) bx qx tx 1 3) =
      E1_3 a r z := by
  simp [second,restore,zeroTail,readR3 c hr,readR7 c hr,readR17 c hr,smul_eq_mul,
    R3,R7,R17,E1_3]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E1_4 (a r : ℂ) (z : V) : ℂ :=
      (((-2*z 0*z 13 +
      ((-4*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 14 +
      (-4*a^(3:ℕ))/(r)*z 3*z 4)) +
      (-2*a*z 3*z 6 +
      ((-4*a^(2:ℕ))/(r)*z 3*z 7 +
      (-4*a^(2:ℕ))/(r)*z 3*z 11))) +
      (((-4*a^(3:ℕ))/(r)*z 4*z 7 +
      (-2*a*z 6*z 7 +
      -4*z 6*z 10)) +
      ((-4*a^(2:ℕ))/(r)*z 7*z 7 +
      ((-4*a^(2:ℕ))/(r)*z 7*z 11 +
      z 8*z 13))))

theorem readE1_4 (z : V) :
    quad a z (second (metric s u) bx qx tx 1 4) =
      E1_4 a r z := by
  simp [second,restore,zeroTail,readR8 c hr,smul_eq_mul,
    R8,E1_4]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E1_5 (a r : ℂ) (z : V) : ℂ :=
      (((-a^(2:ℕ)*z 1*z 12 +
      (r-1)/(2)*z 2*z 13) +
      ((a^(2:ℕ)+r)/(2)*z 4*z 13 +
      a*z 5*z 6)) +
      ((-a^(2:ℕ)*z 5*z 7 +
      -a^(2:ℕ)*z 5*z 11) +
      ((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6*z 13 +
      3*z 8*z 14)))

theorem readE1_5 (z : V) :
    quad a z (second (metric s u) bx qx tx 1 5) =
      E1_5 a r z := by
  simp [second,restore,zeroTail,readR26 c hr,smul_eq_mul,
    R26,E1_5]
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
