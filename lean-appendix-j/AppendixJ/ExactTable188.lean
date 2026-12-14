import AppendixJ.ExactRing
import AppendixJ.MinusUncut

/-! Pull the quadratic form for row 188 back to the common nine-dimensional plane. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Section Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

def block188 (a r : ℂ) (z : V) : ℂ :=
      ((((((-12*r)/(a)*z 0*z 13 +
      (-12*r*z 1*z 13 +
      (-4*a^(2:ℕ)*r)/(a^(2:ℕ)+r)*z 2*z 12)) +
      ((-4*a*r)/(a^(2:ℕ)+r)*z 2*z 14 +
      ((r)/(a)*z 2*z 16 +
      12*a*r*z 3*z 3))) +
      ((8*a^(2:ℕ)*z 3*z 4 +
      ((16*a*r+12*a)*z 3*z 7 +
      (56*r-2)*z 3*z 10)) +
      (18*a*z 3*z 11 +
      (-4*a*r*z 3*z 12 +
      (2-14*r)*z 3*z 14)))) +
      (((2*z 3*z 15 +
      ((24*a^(3:ℕ)*r-4*a^(3:ℕ))/(r)*z 4*z 4 +
      56*a*z 4*z 6)) +
      ((-24*a^(2:ℕ)*r-4*a^(2:ℕ))/(r)*z 4*z 7 +
      (-18*a*z 4*z 10 +
      (-66*a^(2:ℕ)*r-4*a^(2:ℕ))/(r)*z 4*z 11))) +
      ((-32*a^(2:ℕ)*z 4*z 12 +
      (32*a*z 4*z 14 +
      -34*a*z 4*z 15)) +
      ((-6*a^(2:ℕ)-6*r)/(a)*z 4*z 16 +
      (-2*r*z 5*z 13 +
      (-60*r)/(a)*z 6*z 6))))) +
      (((((16*r+60)*z 6*z 7 +
      ((38*r)/(a)*z 6*z 10 +
      (60-18*r)*z 6*z 11)) +
      (-16*r*z 6*z 12 +
      ((-8*r)/(a)*z 6*z 14 +
      (-6*r)/(a)*z 6*z 15))) +
      (((-3*a^(2:ℕ)*r-3*r^(2:ℕ))/(a^(3:ℕ))*z 6*z 16 +
      ((16*r+20)*z 7*z 10 +
      -6*z 7*z 14)) +
      (4*z 7*z 15 +
      ((4*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 7*z 16 +
      (10*r)/(a)*z 8*z 13)))) +
      ((((-12*r)/(a)*z 9*z 13 +
      ((44*r)/(a)*z 10*z 10 +
      18*z 10*z 11)) +
      ((-4*r-4)*z 10*z 12 +
      ((-14*r)/(a)*z 10*z 14 +
      6*a*z 11*z 11))) +
      ((12*a*z 11*z 12 +
      (-4*z 11*z 14 +
      6*z 11*z 15)) +
      (((4*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 11*z 16 +
      4*z 12*z 14) +
      (4*z 12*z 15 +
      (-a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(3:ℕ))*z 13*z 13))))))

theorem plane188 (good : Regular a r) (z : V) :
    Minus.denominator a r 19 * block188 a r (Minus.plane a (a^2/r) (1/a^2) z) =
      Minus.value a r z Minus.q188 := by
  simp [Minus.denominator,Minus.plane,Minus.value,Minus.q188,block188]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
