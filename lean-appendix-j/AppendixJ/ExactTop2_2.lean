import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed2
import AppendixJ.NormalForcing
import AppendixJ.ExactForce2
import AppendixJ.ExactLinear2
import AppendixJ.ExactBrackets2
import AppendixJ.ExactRestore2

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

def B2_2 (a r : ℂ) (z : V) : ℂ :=
      ((((((4*a^(4:ℕ)+4*a^(2:ℕ)*r+4*a^(2:ℕ)+4*r)/(a)*z 0*z 5 +
      (12*a^(4:ℕ)*r-2*a^(4:ℕ)+12*a^(2:ℕ)*r^(2:ℕ)+10*a^(2:ℕ)*r-2*a^(2:ℕ)+12*r^(2:ℕ)-2*r)/(a^(2:ℕ)*r)*z 0*z 8) +
      ((12*a^(2:ℕ)+12*r)/(a^(2:ℕ))*z 0*z 13 +
      ((2*a^(4:ℕ)*r-12*a^(4:ℕ)+2*a^(2:ℕ)*r^(2:ℕ)-10*a^(2:ℕ)*r-12*a^(2:ℕ)+2*r^(2:ℕ)-12*r)/(r)*z 1*z 5 +
      (-4*a^(4:ℕ)-4*a^(2:ℕ)*r-4*a^(2:ℕ)-4*r)/(a*r)*z 1*z 8))) +
      (((12*a^(2:ℕ)+12*r)/(a)*z 1*z 13 +
      ((-a^(2:ℕ)*r^(2:ℕ)+4*a^(2:ℕ)*r-a^(2:ℕ)-r^(2:ℕ)+4*r-1)/(2*r)*z 2*z 2 +
      (-a^(4:ℕ)*r+2*a^(4:ℕ)-a^(2:ℕ)*r^(2:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)-r^(2:ℕ)+2*r)/(r)*z 2*z 4)) +
      ((-2*a^(4:ℕ)*r+a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)-a^(2:ℕ)*r+a^(2:ℕ)-2*r^(2:ℕ)+r)/(a^(2:ℕ)*r)*z 2*z 6 +
      (16*a*z 2*z 12 +
      (20*a^(2:ℕ)*r+2*a^(2:ℕ)+20*r^(2:ℕ)+2*r)/(r)*z 3*z 3)))) +
      ((((16*a^(3:ℕ)+16*a*r)/(r)*z 3*z 4 +
      ((44*a^(2:ℕ)+44*r)/(a)*z 3*z 6 +
      (16*a^(2:ℕ)*r+16*a^(2:ℕ)+16*r^(2:ℕ)+16*r)/(r)*z 3*z 7)) +
      ((24*a^(2:ℕ)+24*r)/(a)*z 3*z 10 +
      ((12*a^(2:ℕ)+12*r)/(r)*z 3*z 11 +
      (2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r^(2:ℕ)+2*r)/(r)*z 3*z 12))) +
      (((4*a^(2:ℕ)+4*r)/(a)*z 3*z 14 +
      ((-a^(6:ℕ)*r+2*a^(6:ℕ)-2*a^(4:ℕ)*r^(2:ℕ)+26*a^(4:ℕ)*r-3*a^(4:ℕ)-a^(2:ℕ)*r^(3:ℕ)+23*a^(2:ℕ)*r^(2:ℕ)-a^(2:ℕ)*r-r^(3:ℕ)+2*r^(2:ℕ))/(2*r^(2:ℕ))*z 4*z 4 +
      (-a^(2:ℕ)*r-a^(2:ℕ)-r^(2:ℕ)-r)/(r)*z 4*z 6)) +
      ((20*a^(3:ℕ)+20*a*r)/(r)*z 4*z 7 +
      ((24*a^(2:ℕ)+24*r)/(r)*z 4*z 10 +
      (8*a^(3:ℕ)+8*a*r)/(r)*z 4*z 11))))) +
      (((((-16*a^(2:ℕ)-16*r)/(r)*z 4*z 14 +
      ((2*a^(2:ℕ)+2*r)/(r)*z 4*z 15 +
      (a^(4:ℕ)+2*a^(2:ℕ)*r+r^(2:ℕ))/(a^(2:ℕ)*r)*z 4*z 16)) +
      ((2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(r)*z 5*z 5 +
      ((4*a^(4:ℕ)*r+4*a^(4:ℕ)+4*a^(2:ℕ)*r^(2:ℕ)+8*a^(2:ℕ)*r+4*a^(2:ℕ)+4*r^(2:ℕ)+4*r)/(a*r)*z 5*z 8 +
      (2*a^(6:ℕ)*r-a^(6:ℕ)-a^(4:ℕ)*r^(2:ℕ)+55*a^(4:ℕ)*r-a^(4:ℕ)-3*a^(2:ℕ)*r^(3:ℕ)+58*a^(2:ℕ)*r^(2:ℕ)-2*a^(2:ℕ)*r+2*r^(3:ℕ)-r^(2:ℕ))/(2*a^(4:ℕ)*r)*z 6*z 6))) +
      (((16*a^(2:ℕ)+16*r)/(a)*z 6*z 7 +
      ((4*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 6*z 10 +
      (4*a^(2:ℕ)+4*r)/(a)*z 6*z 11)) +
      ((-2*a^(2:ℕ)-2*r)/(a)*z 6*z 12 +
      ((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6*z 14 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 15)))) +
      ((((2*a^(2:ℕ)*r+4*a^(2:ℕ)+2*r^(2:ℕ)+4*r)/(r)*z 7*z 7 +
      ((12*a^(2:ℕ)+12*r)/(a)*z 7*z 10 +
      (8*a^(2:ℕ)+8*r)/(r)*z 7*z 11)) +
      ((-4*a^(2:ℕ)-4*r)/(r)*z 7*z 12 +
      ((-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r^(2:ℕ)-2*r)/(a*r)*z 7*z 14 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 8*z 8))) +
      (((-8*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 8*z 13 +
      ((-8*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 10*z 10 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 10*z 14)) +
      ((-8*a^(2:ℕ)-8*r)/(r)*z 11*z 11 +
      ((-2*a^(2:ℕ)-2*r)/(r)*z 11*z 12 +
      (a^(4:ℕ)+2*a^(2:ℕ)*r+r^(2:ℕ))/(a^(4:ℕ))*z 13*z 13))))))

theorem readB2_2 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 2) =
      B2_2 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR2 c hr,R2,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL2 c hr]
  simp only [L2,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (6 : Fin 17) : P) = bx 6 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_b,dir_q,dir_t]
  simp only [readY2_3 c hr,readY2_4 c hr,readY2_6 (r := r),readY2_7 c hr,
    readE2_1 c hr,readE2_2 c hr,
    readS2_0 c hr,readS2_1 c hr,readS2_3 c hr,readS2_4 c hr,readS2_5 c hr,readS2_6 c hr,readS2_7 c hr,readS2_8 c hr,readS2_9 c hr,readS2_10 c hr,readS2_11 c hr,readS2_13 c hr]
  simp [B2_2,rate,
    Y2_3,Y2_4,Y2_6,Y2_7,
    E2_1,E2_2,
    S2_0,S2_1,S2_3,S2_4,S2_5,S2_6,S2_7,S2_8,S2_9,S2_10,S2_11,S2_13]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
