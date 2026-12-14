import AppendixJ.ExactRing
import AppendixJ.MinusUncut

/-! Pull the quadratic form for row 213 back to the common nine-dimensional plane. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Section Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

def block213 (a r : ℂ) (z : V) : ℂ :=
      ((((((2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 0*z 16 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a)*z 1*z 16) +
      ((2*a^(6:ℕ)+2*a^(4:ℕ)*r+2*a^(4:ℕ)+4*a^(2:ℕ)*r+2*r)/(a^(2:ℕ))*z 2*z 13 +
      (-2*a^(6:ℕ)+2*a^(4:ℕ)*r-22*a^(4:ℕ)-20*a^(2:ℕ)-2*r)*z 3*z 5)) +
      (((2*a^(6:ℕ)+6*a^(4:ℕ)*r-18*a^(4:ℕ)+8*a^(2:ℕ)*r-20*a^(2:ℕ)+2*r)/(a)*z 3*z 8 +
      (-2*a^(4:ℕ)*r-6*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)-8*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r^(2:ℕ)-6*r)/(a)*z 3*z 13) +
      ((2*a^(7:ℕ)-10*a^(5:ℕ)*r-8*a^(3:ℕ)*r-2*a^(3:ℕ)+2*a*r)/(r)*z 4*z 5 +
      (-2*a^(6:ℕ)-14*a^(4:ℕ)*r-8*a^(4:ℕ)-16*a^(2:ℕ)*r-6*a^(2:ℕ)-2*r)/(r)*z 4*z 8))) +
      ((((6*a^(4:ℕ)*r+2*a^(4:ℕ)+6*a^(2:ℕ)*r^(2:ℕ)+28*a^(2:ℕ)*r+2*a^(2:ℕ)+6*r^(2:ℕ)+2*r)/(r)*z 4*z 13 +
      (-2*a^(6:ℕ)+2*a^(4:ℕ)*r-14*a^(4:ℕ)-12*a^(2:ℕ)-2*r)/(a)*z 5*z 6) +
      ((2*a^(6:ℕ)-10*a^(4:ℕ)*r-8*a^(2:ℕ)*r-2*a^(2:ℕ)+2*r)/(r)*z 5*z 7 +
      (-2*a^(6:ℕ)+2*a^(4:ℕ)*r-22*a^(4:ℕ)-20*a^(2:ℕ)-2*r)/(a)*z 5*z 10)) +
      (((2*a^(6:ℕ)-10*a^(4:ℕ)*r-8*a^(2:ℕ)*r-2*a^(2:ℕ)+2*r)/(r)*z 5*z 11 +
      (-4*a^(4:ℕ)-4*a^(2:ℕ))*z 5*z 12) +
      ((4*a^(3:ℕ)+4*a)*z 5*z 14 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-r)/(a)*z 5*z 16)))) +
      (((((2*a^(6:ℕ)+6*a^(4:ℕ)*r-10*a^(4:ℕ)+8*a^(2:ℕ)*r-12*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6*z 8 +
      (-2*a^(4:ℕ)*r-3*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)-13*a^(2:ℕ)*r-7*a^(2:ℕ)-2*r^(2:ℕ)-3*r)/(a^(2:ℕ))*z 6*z 13) +
      ((-2*a^(6:ℕ)-14*a^(4:ℕ)*r-8*a^(4:ℕ)-16*a^(2:ℕ)*r-6*a^(2:ℕ)-2*r)/(a*r)*z 7*z 8 +
      (6*a^(4:ℕ)*r+2*a^(4:ℕ)+6*a^(2:ℕ)*r^(2:ℕ)+12*a^(2:ℕ)*r+2*a^(2:ℕ)+6*r^(2:ℕ)+2*r)/(a*r)*z 7*z 13)) +
      (((2*a^(6:ℕ)+6*a^(4:ℕ)*r-18*a^(4:ℕ)+8*a^(2:ℕ)*r-20*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 8*z 10 +
      (-2*a^(6:ℕ)-14*a^(4:ℕ)*r-8*a^(4:ℕ)-16*a^(2:ℕ)*r-6*a^(2:ℕ)-2*r)/(a*r)*z 8*z 11) +
      ((-4*a^(3:ℕ)-4*a)*z 8*z 12 +
      (4*a^(2:ℕ)+4)*z 8*z 14))) +
      ((((-3*a^(4:ℕ)-3*a^(2:ℕ)*r-2*a^(2:ℕ)-3*r)/(a^(2:ℕ))*z 8*z 16 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 9*z 16) +
      ((-2*a^(4:ℕ)*r+2*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)-2*r^(2:ℕ)+2*r)/(a^(2:ℕ))*z 10*z 13 +
      (-2*a^(4:ℕ)*r+2*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)+6*a^(2:ℕ)*r+2*a^(2:ℕ)-2*r^(2:ℕ)+2*r)/(a*r)*z 11*z 13)) +
      (((-11*a^(4:ℕ)-11*a^(2:ℕ)*r-8*a^(2:ℕ)-11*r)/(a)*z 12*z 13 +
      (-11*a^(4:ℕ)-11*a^(2:ℕ)*r-8*a^(2:ℕ)-11*r)/(a^(2:ℕ))*z 13*z 14) +
      (-2*z 13*z 15 +
      (a^(6:ℕ)-12*a^(4:ℕ)*r+11*a^(4:ℕ)-13*a^(2:ℕ)*r^(2:ℕ)+12*a^(2:ℕ)*r+r^(2:ℕ))/(2*a^(4:ℕ))*z 13*z 16)))))

theorem plane213 (good : Regular a r) (z : V) :
    Minus.denominator a r 21 * block213 a r (Minus.plane a (a^2/r) (1/a^2) z) =
      Minus.value a r z Minus.q213 := by
  simp [Minus.denominator,Minus.plane,Minus.value,Minus.q213,block213]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
