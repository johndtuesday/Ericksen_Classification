import AppendixJ.ExactRing
import AppendixJ.MinusUncut

/-! Pull the quadratic form for row 198 back to the common nine-dimensional plane. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Section Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

def block198 (a r : ℂ) (z : V) : ℂ :=
      (((((4*z 0*z 13 +
      4*a*z 1*z 13) +
      ((8*a^(3:ℕ))/(a^(2:ℕ)+r)*z 2*z 12 +
      ((-4*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 14 +
      z 2*z 16))) +
      ((-10*a^(2:ℕ)*z 3*z 3 +
      ((12*a^(3:ℕ)*r+4*a^(3:ℕ))/(r)*z 3*z 4 +
      (8*a^(2:ℕ)*r+4*a^(2:ℕ))/(r)*z 3*z 7)) +
      (2*a*z 3*z 10 +
      ((-24*a^(2:ℕ)*r+4*a^(2:ℕ))/(r)*z 3*z 11 +
      -30*a^(2:ℕ)*z 3*z 12)))) +
      (((6*a*z 3*z 14 +
      (-2*a*z 3*z 15 +
      (-3*a^(2:ℕ)-3*r)/(a)*z 3*z 16)) +
      ((10*a^(4:ℕ))/(r)*z 4*z 4 +
      (12*a^(2:ℕ)*z 4*z 6 +
      (8*a^(3:ℕ))/(r)*z 4*z 7))) +
      (((12*a^(2:ℕ)*r+2*a^(2:ℕ))/(r)*z 4*z 10 +
      ((-4*a^(3:ℕ))/(r)*z 4*z 11 +
      (-2*a^(2:ℕ))/(r)*z 4*z 14)) +
      ((-2*a^(2:ℕ))/(r)*z 4*z 15 +
      ((-a^(2:ℕ)-r)/(r)*z 4*z 16 +
      2*a*z 5*z 13))))) +
      ((((6*z 6*z 6 +
      (8*a*z 6*z 7 +
      12*z 6*z 10)) +
      (14*a*z 6*z 11 +
      (-6*a*z 6*z 12 +
      -2*z 6*z 14))) +
      ((12*z 6*z 15 +
      ((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6*z 16 +
      (2*a^(2:ℕ))/(r)*z 7*z 7)) +
      (12*a*z 7*z 10 +
      ((-12*a^(2:ℕ)*r-2*a^(2:ℕ))/(r)*z 7*z 11 +
      (-8*a^(2:ℕ)*r+2*a^(2:ℕ))/(r)*z 7*z 12)))) +
      (((4*a*z 7*z 14 +
      (-4*a*z 7*z 15 +
      (-2*a^(2:ℕ)-2*r)/(a)*z 7*z 16)) +
      (4*z 9*z 13 +
      (2*z 10*z 10 +
      6*a*z 10*z 11))) +
      ((-10*a*z 10*z 12 +
      (-4*z 10*z 14 +
      8*z 10*z 15)) +
      ((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 10*z 16 +
      ((-4*a^(2:ℕ))/(r)*z 11*z 11 +
      (2*a^(2:ℕ))/(r)*z 11*z 12))))))

theorem plane198 (good : Regular a r) (z : V) :
    Minus.denominator a r 20 * block198 a r (Minus.plane a (a^2/r) (1/a^2) z) =
      Minus.value a r z Minus.q198 := by
  simp [Minus.denominator,Minus.plane,Minus.value,Minus.q198,block198]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
