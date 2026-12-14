import AppendixJ.ExactPolar
import AppendixJ.ExactForce1
import AppendixJ.ExactForce2
import AppendixJ.ExactForce4
import AppendixJ.ExactForce5
import AppendixJ.ExactForce9
import AppendixJ.ExactForce14
import AppendixJ.ExactForce17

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

def E0_0 (a r : ℂ) (z : V) : ℂ :=
      ((((2*z 0*z 1 +
      a*z 1*z 1) +
      (3*z 1*z 9 +
      (3*a*r)/(4*(a^(2:ℕ)+r))*z 2*z 2)) +
      (((5*a)/(2)*z 2*z 4 +
      3*z 2*z 7) +
      (4*z 2*z 11 +
      ((-1)/(a^(2:ℕ)+1)*z 3*z 6 +
      (-1)/(a^(2:ℕ)+1)*z 3*z 10)))) +
      ((((1)/(a^(2:ℕ)+1)*z 3*z 14 +
      (7*a^(5:ℕ)+7*a^(3:ℕ)*r+7*a*r)/(4*r*(a^(2:ℕ)+1))*z 4*z 4) +
      ((5*a)/(2*(a^(2:ℕ)+1))*z 4*z 6 +
      ((a^(4:ℕ)+a^(2:ℕ)*r+r)/(r*(a^(2:ℕ)+1))*z 4*z 7 +
      (a^(4:ℕ)+a^(2:ℕ)*r+r)/(r*(a^(2:ℕ)+1))*z 4*z 11))) +
      (((-3*r)/(4*a*(a^(2:ℕ)+1))*z 6*z 6 +
      (2)/(a^(2:ℕ)+1)*z 6*z 7) +
      ((1)/(a^(2:ℕ)+1)*z 6*z 11 +
      ((a)/(a^(2:ℕ)+1)*z 7*z 7 +
      (1)/(a^(2:ℕ)+1)*z 7*z 10)))))

theorem readE0_0 (z : V) :
    quad a z (second (metric s u) bx qx tx 0 0) =
      E0_0 a r z := by
  simp [second,restore,zeroTail,readR1 c hr,smul_eq_mul,
    R1,E0_0]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E0_1 (a r : ℂ) (z : V) : ℂ :=
      ((((2*z 0*z 3 +
      -2*a*z 0*z 4) +
      (2*z 0*z 11 +
      z 0*z 12)) +
      ((2*a*z 1*z 3 +
      2*z 1*z 10) +
      (-z 1*z 14 +
      a*z 3*z 5))) +
      (((-z 3*z 8 +
      z 3*z 9) +
      ((3*a^(2:ℕ)+3*r)/(2*a^(2:ℕ))*z 3*z 13 +
      2*z 5*z 10)) +
      ((z 5*z 14 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(3:ℕ))*z 6*z 8) +
      (-z 8*z 11 +
      z 8*z 12))))

theorem readE0_1 (z : V) :
    quad a z (second (metric s u) bx qx tx 0 1) =
      E0_1 a r z := by
  simp [second,restore,zeroTail,readR9 c hr,smul_eq_mul,
    R9,E0_1]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E0_2 (a r : ℂ) (z : V) : ℂ :=
      (((2*z 1*z 3 +
      2*z 1*z 11) +
      ((r)/(2*a^(2:ℕ))*z 2*z 13 +
      -z 3*z 5)) +
      ((z 4*z 9 +
      (-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 4*z 13) +
      (z 5*z 11 +
      (1)/(a)*z 7*z 8)))

theorem readE0_2 (z : V) :
    quad a z (second (metric s u) bx qx tx 0 2) =
      E0_2 a r z := by
  simp [second,restore,zeroTail,readR2 c hr,readR4 c hr,smul_eq_mul,
    R2,R4,E0_2]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E0_3 (a r : ℂ) (z : V) : ℂ :=
      ((((1)/(a^(2:ℕ))*z 0*z 14 +
      (r-1)/(2*a^(2:ℕ))*z 2*z 13) +
      ((1)/(a)*z 3*z 8 +
      -z 4*z 8)) +
      (((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 4*z 13 +
      3*z 5*z 12) +
      ((a^(2:ℕ)+r)/(2*a^(4:ℕ))*z 6*z 13 +
      (1)/(a^(2:ℕ))*z 8*z 10)))

theorem readE0_3 (z : V) :
    quad a z (second (metric s u) bx qx tx 0 3) =
      E0_3 a r z := by
  simp [second,restore,zeroTail,readR14 c hr,smul_eq_mul,
    R14,E0_3]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E0_4 (a r : ℂ) (z : V) : ℂ :=
      (((2*z 1*z 13 +
      ((4*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 12 +
      4*a*z 3*z 3)) +
      (2*z 3*z 6 +
      (4*z 3*z 10 +
      (-2*a^(3:ℕ))/(r)*z 4*z 4))) +
      ((-2*a*z 4*z 6 +
      ((2*a^(2:ℕ))/(r)*z 4*z 7 +
      (2*a^(2:ℕ))/(r)*z 4*z 11)) +
      (z 5*z 13 +
      (-2*z 6*z 11 +
      -2*z 6*z 12))))

theorem readE0_4 (z : V) :
    quad a z (second (metric s u) bx qx tx 0 4) =
      E0_4 a r z := by
  simp [second,restore,zeroTail,readR5 c hr,smul_eq_mul,
    R5,E0_4]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def E0_5 (a r : ℂ) (z : V) : ℂ :=
      (((z 0*z 12 +
      (-a^(2:ℕ)-1)*z 2*z 5) +
      (a*z 3*z 5 +
      (3*a^(2:ℕ)+3*r)/(2*a^(2:ℕ))*z 3*z 13)) +
      ((-a^(2:ℕ)*z 4*z 5 +
      z 5*z 10) +
      (2*z 5*z 14 +
      ((a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(3:ℕ))*z 6*z 8 +
      z 8*z 12))))

theorem readE0_5 (z : V) :
    quad a z (second (metric s u) bx qx tx 0 5) =
      E0_5 a r z := by
  simp [second,restore,zeroTail,readR17 c hr,smul_eq_mul,
    R17,E0_5]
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
