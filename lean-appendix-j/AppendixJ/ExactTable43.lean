import AppendixJ.ExactRing
import AppendixJ.MinusUncut

/-! Pull the quadratic form for row 43 back to the common nine-dimensional plane. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Section Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

def block43 (a r : ℂ) (z : V) : ℂ :=
      ((((((2*r)/(a^(2:ℕ))*z 0*z 13 +
      (2*r)/(a)*z 1*z 13) +
      ((4*a*r)/(a^(2:ℕ)+r)*z 2*z 12 +
      (r)/(2*a^(2:ℕ))*z 2*z 16)) +
      ((2*a*z 3*z 4 +
      (4*r)/(a)*z 3*z 6) +
      ((2-2*r)*z 3*z 7 +
      ((-6*r)/(a)*z 3*z 10 +
      2*z 3*z 11)))) +
      ((((4*r)/(a)*z 3*z 14 +
      -4*a^(2:ℕ)*z 4*z 4) +
      (4*a*z 4*z 7 +
      7*z 4*z 10)) +
      ((9*a*z 4*z 11 +
      4*a*z 4*z 12) +
      (-3*z 4*z 14 +
      (5*z 4*z 15 +
      (-r)/(a)*z 5*z 13))))) +
      (((((12*r)/(a^(2:ℕ))*z 6*z 6 +
      (-2*r)/(a)*z 6*z 7) +
      ((-3*r)/(a^(2:ℕ))*z 6*z 10 +
      (3*r)/(a)*z 6*z 11)) +
      (((2*r)/(a)*z 6*z 12 +
      (3*r)/(a^(2:ℕ))*z 6*z 14) +
      ((r)/(a^(2:ℕ))*z 6*z 15 +
      ((a^(2:ℕ)*r+r^(2:ℕ))/(2*a^(4:ℕ))*z 6*z 16 +
      (-2*r)/(a)*z 7*z 10)))) +
      (((2*z 7*z 11 +
      4*z 7*z 12) +
      ((-r)/(a^(2:ℕ))*z 8*z 13 +
      (2*r)/(a^(2:ℕ))*z 9*z 13)) +
      (((-6*r)/(a^(2:ℕ))*z 10*z 10 +
      (4*r)/(a^(2:ℕ))*z 10*z 14) +
      (2*z 11*z 11 +
      (4*z 11*z 12 +
      (-a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(4:ℕ))*z 13*z 13))))))

theorem plane43 (good : Regular a r) (z : V) :
    Minus.denominator a r 6 * block43 a r (Minus.plane a (a^2/r) (1/a^2) z) =
      Minus.value a r z Minus.q43 := by
  simp [Minus.denominator,Minus.plane,Minus.value,Minus.q43,block43]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
