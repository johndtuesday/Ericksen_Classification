import AppendixJ.ExactRing
import AppendixJ.MinusUncut

/-! Pull the quadratic form for row 47 back to the common nine-dimensional plane. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Section Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

def block47 (a r : ℂ) (z : V) : ℂ :=
      (((((2*z 0*z 13 +
      2*a*z 1*z 13) +
      ((8*a^(3:ℕ))/(a^(2:ℕ)+r)*z 2*z 12 +
      (-6*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 14)) +
      (((3)/(2)*z 2*z 16 +
      (-2*a^(3:ℕ))/(r)*z 3*z 4) +
      (2*a*z 3*z 6 +
      (-2*a^(2:ℕ)*r-2*a^(2:ℕ))/(r)*z 3*z 7))) +
      (((-2*a*z 3*z 10 +
      (-2*a^(2:ℕ))/(r)*z 3*z 11) +
      (4*a*z 3*z 14 +
      (-4*a^(4:ℕ))/(r)*z 4*z 4)) +
      (((-2*a^(3:ℕ))/(r)*z 4*z 7 +
      (5*a^(2:ℕ))/(r)*z 4*z 10) +
      ((3*a^(3:ℕ))/(r)*z 4*z 11 +
      ((4*a^(3:ℕ))/(r)*z 4*z 12 +
      (-3*a^(2:ℕ))/(r)*z 4*z 14))))) +
      (((((3*a^(2:ℕ))/(r)*z 4*z 15 +
      -a*z 5*z 13) +
      (8*z 6*z 6 +
      -2*a*z 6*z 7)) +
      ((z 6*z 10 +
      a*z 6*z 11) +
      (3*z 6*z 14 +
      (z 6*z 15 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 6*z 16)))) +
      ((((-4*a^(2:ℕ))/(r)*z 7*z 7 +
      -2*a*z 7*z 10) +
      ((-4*a^(2:ℕ))/(r)*z 7*z 11 +
      (4*a^(2:ℕ))/(r)*z 7*z 12)) +
      ((-2*z 8*z 13 +
      2*z 9*z 13) +
      (-2*z 10*z 10 +
      (4*z 10*z 14 +
      (4*a^(2:ℕ))/(r)*z 11*z 12))))))

theorem plane47 (good : Regular a r) (z : V) :
    Minus.denominator a r 7 * block47 a r (Minus.plane a (a^2/r) (1/a^2) z) =
      Minus.value a r z Minus.q47 := by
  simp [Minus.denominator,Minus.plane,Minus.value,Minus.q47,block47]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
