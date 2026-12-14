import AppendixJ.ExactRing
import AppendixJ.MinusUncut

/-! Pull the quadratic form for row 49 back to the common nine-dimensional plane. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Section Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

def block49 (a r : ℂ) (z : V) : ℂ :=
      ((((((2*a^(2:ℕ)+2)*z 2*z 3 +
      (2*a^(3:ℕ)+2*a)/(r)*z 2*z 4) +
      ((2*a^(2:ℕ)+2)/(a)*z 2*z 6 +
      (2*a^(2:ℕ)+2)/(r)*z 2*z 7)) +
      (((2*a^(2:ℕ)+2)/(a)*z 2*z 10 +
      (2*a^(2:ℕ)+2)/(r)*z 2*z 11) +
      ((2*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 12 +
      (-2*a)/(a^(2:ℕ)+r)*z 2*z 14))) +
      (((-6*a*z 3*z 3 +
      -6*a^(2:ℕ)*z 3*z 4) +
      ((-2*a^(4:ℕ)-6*a^(2:ℕ)*r-2*r)/(a^(2:ℕ))*z 3*z 6 +
      -4*z 3*z 10)) +
      ((-8*a*z 3*z 11 +
      -10*a*z 3*z 12) +
      (2*z 3*z 14 +
      -2*z 3*z 15)))) +
      (((((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 3*z 16 +
      (12*a^(3:ℕ))/(r)*z 4*z 4) +
      ((-2*a^(4:ℕ)-12*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a*r)*z 4*z 6 +
      (4*a^(2:ℕ))/(r)*z 4*z 7)) +
      ((-6*a*z 4*z 10 +
      (4*a^(2:ℕ))/(r)*z 4*z 11) +
      (z 5*z 13 +
      (-2*a^(4:ℕ)-6*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 6*z 6))) +
      ((((-2*a^(4:ℕ)-6*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(2:ℕ)*r)*z 6*z 7 +
      (-2*a^(4:ℕ)-6*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 6*z 10) +
      ((-2*a^(4:ℕ)-2*a^(2:ℕ)-2*r)/(a^(2:ℕ)*r)*z 6*z 11 +
      -2*z 6*z 12)) +
      (((2)/(a)*z 6*z 14 +
      (1)/(a)*z 8*z 13) +
      (-2*z 10*z 11 +
      -6*z 10*z 12)))))

theorem plane49 (good : Regular a r) (z : V) :
    Minus.denominator a r 8 * block49 a r (Minus.plane a (a^2/r) (1/a^2) z) =
      Minus.value a r z Minus.q49 := by
  simp [Minus.denominator,Minus.plane,Minus.value,Minus.q49,block49]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
