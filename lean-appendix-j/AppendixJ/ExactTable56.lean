import AppendixJ.ExactRing
import AppendixJ.MinusUncut

/-! Pull the quadratic form for row 56 back to the common nine-dimensional plane. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Section Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

def block56 (a r : ℂ) (z : V) : ℂ :=
      (((((((-12*a^(3:ℕ)-12*a)*z 0*z 5 +
      (-12*a^(2:ℕ)-12)*z 0*z 8) +
      ((2*a^(4:ℕ)+2*a^(2:ℕ)*r-4*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 0*z 13 +
      (-12*a^(4:ℕ)-12*a^(2:ℕ))*z 1*z 5)) +
      (((-12*a^(3:ℕ)-12*a)*z 1*z 8 +
      (4*a^(4:ℕ)+4*a^(2:ℕ)*r-2*a^(2:ℕ)+4*r)/(a)*z 1*z 13) +
      ((4*a^(5:ℕ)+4*a^(3:ℕ)*r+10*a^(3:ℕ)+4*a*r)/(a^(2:ℕ)+r)*z 2*z 12 +
      (-6*a^(4:ℕ)-18*a^(2:ℕ)*r-8*a^(2:ℕ)-6*r)/(a^(2:ℕ)+r)*z 2*z 14))) +
      ((((3*a^(4:ℕ)+a^(2:ℕ)*r+4*a^(2:ℕ)+3*r)/(2*a^(2:ℕ))*z 2*z 16 +
      (4*a^(4:ℕ)+12*a^(2:ℕ)*r-38*a^(2:ℕ)+4*r)*z 3*z 3) +
      ((-2*a^(5:ℕ)-10*a^(3:ℕ)*r-2*a*r)/(r)*z 3*z 4 +
      (-14*a*r-18*a)*z 3*z 6)) +
      (((2*a^(4:ℕ)*r-2*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)+38*a^(2:ℕ)*r+2*r^(2:ℕ)-2*r)/(r)*z 3*z 7 +
      (6*a^(4:ℕ)+18*a^(2:ℕ)*r-22*a^(2:ℕ)+6*r)/(a)*z 3*z 10) +
      ((-2*a^(4:ℕ)-20*a^(2:ℕ)*r-2*r)/(r)*z 3*z 11 +
      -54*a^(2:ℕ)*z 3*z 12)))) +
      (((((4*a*r+2*a)*z 3*z 14 +
      -8*a*z 3*z 15) +
      ((-8*a^(2:ℕ)-8*r)/(a)*z 3*z 16 +
      (-4*a^(4:ℕ)*r-38*a^(4:ℕ))/(r)*z 4*z 4)) +
      ((78*a^(2:ℕ)*z 4*z 6 +
      (-32*a^(3:ℕ)*r-74*a^(3:ℕ))/(r)*z 4*z 7) +
      ((a^(4:ℕ)-17*a^(2:ℕ)*r+r)/(r)*z 4*z 10 +
      (-a^(5:ℕ)-15*a^(3:ℕ)*r-70*a^(3:ℕ)-a*r)/(r)*z 4*z 11))) +
      ((((2*a^(5:ℕ)-2*a^(3:ℕ)*r+2*a^(3:ℕ)+2*a*r)/(r)*z 4*z 12 +
      (-a^(4:ℕ)+3*a^(2:ℕ)*r-r)/(r)*z 4*z 14) +
      ((-a^(4:ℕ)-3*a^(2:ℕ)*r-r)/(r)*z 4*z 15 +
      (-6*a^(2:ℕ)*r-a^(2:ℕ)-6*r^(2:ℕ)-r)/(r)*z 4*z 16)) +
      (((-8*a^(4:ℕ)-8*a^(2:ℕ))*z 5*z 5 +
      (-12*a^(3:ℕ)-12*a)*z 5*z 9) +
      ((-6*a^(4:ℕ)-6*a^(2:ℕ)*r-4*a^(2:ℕ)-6*r)/(a)*z 5*z 13 +
      (8-34*r)*z 6*z 6))))) +
      ((((((2*a^(4:ℕ)-2*a^(2:ℕ)*r+126*a^(2:ℕ)+2*r)/(a)*z 6*z 7 +
      (-a^(4:ℕ)-21*a^(2:ℕ)*r+26*a^(2:ℕ)-r)/(a^(2:ℕ))*z 6*z 10) +
      ((-3*a^(4:ℕ)+3*a^(2:ℕ)*r+90*a^(2:ℕ)-3*r)/(a)*z 6*z 11 +
      (-2*a^(4:ℕ)+2*a^(2:ℕ)*r-16*a^(2:ℕ)-2*r)/(a)*z 6*z 12)) +
      (((a^(4:ℕ)+3*a^(2:ℕ)*r-18*a^(2:ℕ)+r)/(a^(2:ℕ))*z 6*z 14 +
      (-a^(4:ℕ)+a^(2:ℕ)*r-2*a^(2:ℕ)-r)/(a^(2:ℕ))*z 6*z 15) +
      ((-a^(6:ℕ)+2*a^(4:ℕ)+a^(2:ℕ)*r^(2:ℕ)+a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(4:ℕ))*z 6*z 16 +
      (-4*a^(4:ℕ)-20*a^(2:ℕ)*r-24*a^(2:ℕ)-4*r)/(r)*z 7*z 7))) +
      ((((2*a^(4:ℕ)-2*a^(2:ℕ)*r+42*a^(2:ℕ)+2*r)/(a)*z 7*z 10 +
      (-6*a^(4:ℕ)+16*a^(2:ℕ)*r-44*a^(2:ℕ)-6*r)/(r)*z 7*z 11) +
      ((2*a^(4:ℕ)+26*a^(2:ℕ)*r+4*a^(2:ℕ)+2*r)/(r)*z 7*z 12 +
      -12*a*z 7*z 14)) +
      ((22*a*z 7*z 15 +
      (7*a^(2:ℕ)+7*r)/(a)*z 7*z 16) +
      ((8*a^(2:ℕ)+8)*z 8*z 8 +
      (-12*a^(2:ℕ)-12)*z 8*z 9)))) +
      (((((-6*a^(4:ℕ)-12*a^(2:ℕ)*r-6*r)/(a^(2:ℕ))*z 8*z 13 +
      (4*a^(4:ℕ)+4*a^(2:ℕ)*r-2*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 9*z 13) +
      ((2*a^(4:ℕ)+6*a^(2:ℕ)*r+14*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 10*z 10 +
      36*a*z 10*z 11)) +
      ((-22*a*z 10*z 12 +
      (4*r-18)*z 10*z 14) +
      (18*z 10*z 15 +
      (a^(2:ℕ)+r)/(a^(2:ℕ))*z 10*z 16))) +
      ((((-2*a^(4:ℕ)-6*a^(2:ℕ)*r-20*a^(2:ℕ)-2*r)/(r)*z 11*z 11 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)*r+4*a^(2:ℕ)+2*r)/(r)*z 11*z 12) +
      (-16*a*z 11*z 14 +
      -12*a^(2:ℕ)*z 12*z 12)) +
      ((4*a*z 12*z 14 +
      (-a^(6:ℕ)-9*a^(4:ℕ)*r+a^(4:ℕ)-8*a^(2:ℕ)*r^(2:ℕ)-r^(2:ℕ))/(2*a^(4:ℕ))*z 13*z 13) +
      (-6*z 14*z 14 +
      (-10*z 14*z 15 +
      (3*a^(2:ℕ)+3*r)/(a^(2:ℕ))*z 14*z 16)))))))

theorem plane56 (good : Regular a r) (z : V) :
    Minus.denominator a r 9 * block56 a r (Minus.plane a (a^2/r) (1/a^2) z) =
      Minus.value a r z Minus.q56 := by
  have hu : Minus.Units a r := ⟨good.1,good.2.1,good.2.2.1,good.2.2.2.1⟩
  rw [mul_comm,← eq_div_iff (denominator_ne hu 9)]
  simp [Minus.denominator,Minus.plane,Minus.value,Minus.q56,block56]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
