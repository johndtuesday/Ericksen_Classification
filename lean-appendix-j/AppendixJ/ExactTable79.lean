import AppendixJ.ExactRing
import AppendixJ.MinusUncut

/-! Pull the quadratic form for row 79 back to the common nine-dimensional plane. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Section Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

def block79 (a r : ℂ) (z : V) : ℂ :=
      (((((-48*a*z 0*z 3 +
      ((16*a^(2:ℕ))/(r)*z 0*z 4 +
      -64*z 0*z 6)) +
      ((-8*z 0*z 10 +
      -24*a*z 0*z 11) +
      (-12*a*z 0*z 12 +
      -4*z 0*z 14))) +
      ((8*z 0*z 15 +
      ((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 0*z 16 +
      -48*a^(2:ℕ)*z 1*z 3)) +
      (((16*a^(3:ℕ))/(r)*z 1*z 4 +
      -64*a*z 1*z 6) +
      (16*a*z 1*z 10 +
      -96*a^(2:ℕ)*z 1*z 11)))) +
      (((-68*a^(2:ℕ)*z 1*z 12 +
      (28*a*z 1*z 14 +
      -16*a*z 1*z 15)) +
      (((-13*a^(2:ℕ)-13*r)/(a)*z 1*z 16 +
      (-2*a^(3:ℕ)-2*a)*z 2*z 5) +
      ((2*a^(2:ℕ)+2)*z 2*z 8 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(2:ℕ))*z 2*z 13))) +
      (((-4*a^(4:ℕ)-2*a^(2:ℕ)*r-4*a^(2:ℕ)-4*r)*z 3*z 5 +
      ((-4*a^(4:ℕ)+2*a^(2:ℕ)*r+8*a^(2:ℕ)-4*r)/(a)*z 3*z 8 +
      -48*a*z 3*z 9)) +
      (((2*a^(6:ℕ)+4*a^(4:ℕ)*r-13*a^(4:ℕ)+2*a^(2:ℕ)*r^(2:ℕ)-11*a^(2:ℕ)*r+2*r^(2:ℕ))/(a^(3:ℕ))*z 3*z 13 +
      (-2*a^(5:ℕ)-6*a^(3:ℕ)*r+12*a^(3:ℕ)-2*a*r)/(r)*z 4*z 5) +
      ((2*a^(4:ℕ)+6*a^(2:ℕ)*r-8*a^(2:ℕ)+2*r)/(r)*z 4*z 8 +
      (16*a^(2:ℕ))/(r)*z 4*z 9))))) +
      (((((-9*a^(2:ℕ)*r+3*a^(2:ℕ)-9*r^(2:ℕ)+3*r)/(r)*z 4*z 13 +
      ((-4*a^(4:ℕ)-2*a^(2:ℕ)*r-8*a^(2:ℕ)-4*r)/(a)*z 5*z 6 +
      (-2*a^(4:ℕ)-14*a^(2:ℕ)*r+8*a^(2:ℕ)-2*r)/(r)*z 5*z 7)) +
      (((-4*a^(4:ℕ)-2*a^(2:ℕ)*r+14*a^(2:ℕ)-4*r)/(a)*z 5*z 10 +
      (-2*a^(4:ℕ)-60*a^(2:ℕ)*r+8*a^(2:ℕ)-2*r)/(r)*z 5*z 11) +
      (-20*a^(2:ℕ)*z 5*z 12 +
      -10*a*z 5*z 14))) +
      ((-6*a*z 5*z 15 +
      ((-2*a^(2:ℕ)-2*r)/(a)*z 5*z 16 +
      (-4*a^(4:ℕ)+2*a^(2:ℕ)*r+12*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 6*z 8)) +
      ((-64*z 6*z 9 +
      (2*a^(6:ℕ)+4*a^(4:ℕ)*r-14*a^(4:ℕ)+2*a^(2:ℕ)*r^(2:ℕ)-12*a^(2:ℕ)*r+2*r^(2:ℕ))/(a^(4:ℕ))*z 6*z 13) +
      ((2*a^(4:ℕ)+14*a^(2:ℕ)*r-4*a^(2:ℕ)+2*r)/(a*r)*z 7*z 8 +
      (-9*a^(2:ℕ)-9*r)/(a)*z 7*z 13)))) +
      ((((-4*a^(4:ℕ)+2*a^(2:ℕ)*r-4*r)/(a^(2:ℕ))*z 8*z 10 +
      ((2*a^(4:ℕ)+30*a^(2:ℕ)*r-4*a^(2:ℕ)+2*r)/(a*r)*z 8*z 11 +
      20*z 8*z 14)) +
      ((-4*z 8*z 15 +
      (-5*a^(2:ℕ)-5*r)/(a^(2:ℕ))*z 8*z 16) +
      (-8*z 9*z 10 +
      -24*a*z 9*z 11))) +
      ((-16*a*z 9*z 12 +
      (8*z 9*z 15 +
      (-a^(2:ℕ)-r)/(a^(2:ℕ))*z 9*z 16)) +
      (((2*a^(6:ℕ)+4*a^(4:ℕ)*r-5*a^(4:ℕ)+2*a^(2:ℕ)*r^(2:ℕ)-3*a^(2:ℕ)*r+2*r^(2:ℕ))/(a^(4:ℕ))*z 10*z 13 +
      (-21*a^(2:ℕ)-21*r)/(a)*z 11*z 13) +
      ((-9*a^(2:ℕ)-9*r)/(a)*z 12*z 13 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 13*z 14))))))

theorem plane79 (good : Regular a r) (z : V) :
    Minus.denominator a r 10 * block79 a r (Minus.plane a (a^2/r) (1/a^2) z) =
      Minus.value a r z Minus.q79 := by
  have hu : Minus.Units a r := ⟨good.1,good.2.1,good.2.2.1,good.2.2.2.1⟩
  rw [mul_comm,← eq_div_iff (denominator_ne hu 10)]
  simp [Minus.denominator,Minus.plane,Minus.value,Minus.q79,block79]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
