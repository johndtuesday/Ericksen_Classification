import AppendixJ.ExactRing
import AppendixJ.MinusUncut

/-! Pull the quadratic form for row 187 back to the common nine-dimensional plane. -/

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Section Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

def block187 (a r : ℂ) (z : V) : ℂ :=
      ((((((12*r)/(a^(2:ℕ))*z 0*z 13 +
      ((12*r)/(a)*z 1*z 13 +
      (4*a*r)/(a^(2:ℕ)+r)*z 2*z 12)) +
      ((4*r)/(a^(2:ℕ)+r)*z 2*z 14 +
      ((r)/(a^(2:ℕ))*z 2*z 16 +
      -8*r*z 3*z 3))) +
      (((24*a*r+8*a)*z 3*z 4 +
      ((16*r)/(a)*z 3*z 6 +
      (8-16*r)*z 3*z 7)) +
      (((-52*r)/(a)*z 3*z 10 +
      (8-28*r)*z 3*z 11) +
      (-2*r*z 3*z 12 +
      (24*r)/(a)*z 3*z 14)))) +
      ((((-16*r)/(a)*z 3*z 15 +
      (-32*a^(2:ℕ)*z 4*z 4 +
      24*r*z 4*z 6)) +
      ((16*a*z 4*z 7 +
      (24*r+40)*z 4*z 10) +
      (48*a*z 4*z 11 +
      10*a*z 4*z 12))) +
      ((-12*z 4*z 14 +
      (32*z 4*z 15 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 4*z 16)) +
      (((-2*r)/(a)*z 5*z 13 +
      (72*r)/(a^(2:ℕ))*z 6*z 6) +
      ((-16*r)/(a)*z 6*z 7 +
      (-28*r)/(a^(2:ℕ))*z 6*z 10))))) +
      (((((-4*r)/(a)*z 6*z 11 +
      ((10*r)/(a)*z 6*z 12 +
      (20*r)/(a^(2:ℕ))*z 6*z 14)) +
      ((-8*r)/(a^(2:ℕ))*z 6*z 15 +
      ((3*a^(2:ℕ)*r+3*r^(2:ℕ))/(a^(4:ℕ))*z 6*z 16 +
      (-14*r)/(a)*z 7*z 10))) +
      (((8-6*r)*z 7*z 11 +
      ((6-4*r)*z 7*z 12 +
      (2*r+4)/(a)*z 7*z 14)) +
      (((-2*r)/(a)*z 7*z 15 +
      (-a^(2:ℕ)*r-r^(2:ℕ))/(a^(3:ℕ))*z 7*z 16) +
      ((-6*r)/(a^(2:ℕ))*z 8*z 13 +
      (12*r)/(a^(2:ℕ))*z 9*z 13)))) +
      ((((-38*r)/(a^(2:ℕ))*z 10*z 10 +
      ((-46*r)/(a)*z 10*z 11 +
      (-14*r)/(a)*z 10*z 12)) +
      (((26*r)/(a^(2:ℕ))*z 10*z 14 +
      (-22*r)/(a^(2:ℕ))*z 10*z 15) +
      ((-3*a^(2:ℕ)*r-3*r^(2:ℕ))/(a^(4:ℕ))*z 10*z 16 +
      8*z 11*z 11))) +
      ((6*z 11*z 12 +
      ((12*r+4)/(a)*z 11*z 14 +
      (8*r)/(a)*z 12*z 14)) +
      (((-3*a^(2:ℕ)*r-3*r^(2:ℕ))/(2*a^(4:ℕ))*z 13*z 13 +
      (-4*r)/(a^(2:ℕ))*z 14*z 14) +
      ((4*r)/(a^(2:ℕ))*z 14*z 15 +
      (2*a^(2:ℕ)*r+2*r^(2:ℕ))/(a^(4:ℕ))*z 14*z 16))))))

theorem plane187 (good : Regular a r) (z : V) :
    Minus.denominator a r 18 * block187 a r (Minus.plane a (a^2/r) (1/a^2) z) =
      Minus.value a r z Minus.q187 := by
  simp [Minus.denominator,Minus.plane,Minus.value,Minus.q187,block187]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
